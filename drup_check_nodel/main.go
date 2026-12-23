// drup_check_nodel: forward DRUP proof checker, written separately from drup_check. Deletion
// lines are ignored (sound: the database only holds original clauses and verified lemmas).
// Each lemma is checked by asserting its negation plus all unit clauses and running unit
// propagation with two watched literals; a conflict means the lemma is RUP. Prints VERIFIED
// only if every lemma is RUP and the empty clause is derived; otherwise prints FAILED and
// exits with code 1.
// Usage: drup_check_nodel file.cnf file.drup
package main

import (
	"bufio"
	"fmt"
	"os"
	"strconv"
	"strings"
)

var (
	cls     [][]int32
	watches [][]int32 // index by lit code
	units   []int32
	val     []int8
	trail   []int32
)

func code(l int32) int32 {
	if l > 0 {
		return 2 * l
	}
	return -2*l + 1
}
func value(l int32) int8 {
	if l > 0 {
		return val[l]
	}
	return -val[-l]
}
func assign(l int32) {
	if l > 0 {
		val[l] = 1
	} else {
		val[-l] = -1
	}
	trail = append(trail, l)
}

func dedup(c []int32) []int32 {
	out := c[:0:0]
	seen := map[int32]bool{}
	for _, l := range c {
		if !seen[l] {
			seen[l] = true
			out = append(out, l)
		}
	}
	return out
}

func add(c []int32) {
	c = dedup(c)
	if len(c) == 1 {
		units = append(units, c[0])
		return
	}
	id := int32(len(cls))
	cls = append(cls, c)
	watches[code(c[0])] = append(watches[code(c[0])], id)
	watches[code(c[1])] = append(watches[code(c[1])], id)
}

func rup(lemma []int32) bool {
	trail = trail[:0]
	conflict := false
	try := func(l int32) {
		if conflict {
			return
		}
		switch value(l) {
		case -1:
			conflict = true
		case 0:
			assign(l)
		}
	}
	for _, l := range lemma {
		try(-l)
	}
	for _, l := range units {
		try(l)
	}
	q := 0
	for !conflict && q < len(trail) {
		fl := -trail[q]
		q++
		wc := code(fl)
		ws := watches[wc]
		keep := ws[:0]
		k := 0
		for k < len(ws) {
			id := ws[k]
			k++
			c := cls[id]
			if c[0] == fl {
				c[0], c[1] = c[1], c[0]
			}
			if value(c[0]) == 1 {
				keep = append(keep, id)
				continue
			}
			moved := false
			for j := 2; j < len(c); j++ {
				if value(c[j]) != -1 {
					c[1], c[j] = c[j], c[1]
					watches[code(c[1])] = append(watches[code(c[1])], id)
					moved = true
					break
				}
			}
			if moved {
				continue
			}
			keep = append(keep, id)
			v0 := value(c[0])
			if v0 == -1 {
				conflict = true
				keep = append(keep, ws[k:]...)
				break
			}
			if v0 == 0 {
				assign(c[0])
			}
		}
		watches[wc] = keep
	}
	for _, l := range trail {
		if l > 0 {
			val[l] = 0
		} else {
			val[-l] = 0
		}
	}
	return conflict
}

func parse(line string) []int32 {
	fs := strings.Fields(line)
	out := make([]int32, 0, len(fs))
	for _, f := range fs {
		x, err := strconv.Atoi(f)
		if err != nil {
			panic(err)
		}
		if x == 0 {
			return out
		}
		out = append(out, int32(x))
	}
	panic("clause without terminating 0")
}

func scan(path string, f func(string)) {
	h, err := os.Open(path)
	if err != nil {
		panic(err)
	}
	defer h.Close()
	sc := bufio.NewScanner(h)
	sc.Buffer(make([]byte, 1<<20), 1<<28)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" || line[0] == 'c' || line[0] == 'p' {
			continue
		}
		f(line)
	}
}

func main() {
	maxv := int32(0)
	var cnf, proof [][]int32
	var isDel []bool
	scan(os.Args[1], func(s string) { cnf = append(cnf, parse(s)) })
	scan(os.Args[2], func(s string) {
		if s[0] == 'd' {
			isDel = append(isDel, true)
			proof = append(proof, nil)
			return
		}
		isDel = append(isDel, false)
		proof = append(proof, parse(s))
	})
	for _, set := range [][][]int32{cnf, proof} {
		for _, c := range set {
			for _, l := range c {
				if l > maxv {
					maxv = l
				}
				if -l > maxv {
					maxv = -l
				}
			}
		}
	}
	val = make([]int8, maxv+1)
	watches = make([][]int32, 2*maxv+2)
	for _, c := range cnf {
		if len(c) == 0 {
			fmt.Println("CNF contains the empty clause")
			os.Exit(1)
		}
		add(c)
	}
	n, dels := 0, 0
	empty := false
	for i, c := range proof {
		if isDel[i] {
			dels++
			continue
		}
		n++
		if !rup(c) {
			fmt.Printf("FAILED: lemma %d not RUP: %v\n", n, c)
			os.Exit(1)
		}
		if len(c) == 0 {
			empty = true
			break
		}
		add(append([]int32(nil), c...))
	}
	if !empty && rup(nil) {
		empty = true
	}
	if empty {
		fmt.Printf("VERIFIED: %d lemmas RUP, %d deletion lines ignored, empty clause derived\n", n, dels)
		return
	}
	fmt.Printf("FAILED: %d lemmas RUP but empty clause not derived\n", n)
	os.Exit(1)
}
