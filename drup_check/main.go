// drup_check: forward DRUP checker (RUP lemmas; deletions applied unless the third argument is ignore-deletions).
// Usage: drup_check file.cnf file.drup  -> prints VERIFIED if every lemma is RUP and the empty clause is derived.
package main

import (
	"bufio"
	"fmt"
	"os"
	"strconv"
	"strings"
)

type clause struct {
	lits []int
	del  bool
}

var (
	nv      int
	cls     []*clause
	watches map[int][]int // literal -> clause indices watching it
	val     []int8        // indexed by var: 0 unassigned, 1 true, -1 false
	trail   []int
)

func value(l int) int8 {
	v := val[abs(l)]
	if l < 0 {
		return -v
	}
	return v
}
func abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}
func assign(l int) {
	if l > 0 {
		val[l] = 1
	} else {
		val[-l] = -1
	}
	trail = append(trail, l)
}

func key(lits []int) string {
	s := append([]int(nil), lits...)
	// simple insertion sort
	for i := 1; i < len(s); i++ {
		for j := i; j > 0 && s[j-1] > s[j]; j-- {
			s[j-1], s[j] = s[j], s[j-1]
		}
	}
	return fmt.Sprint(s)
}

var index = map[string][]int{}

func addClause(lits []int) {
	c := &clause{lits: append([]int(nil), lits...)}
	cls = append(cls, c)
	id := len(cls) - 1
	index[key(lits)] = append(index[key(lits)], id)
	if len(lits) >= 2 {
		watches[lits[0]] = append(watches[lits[0]], id)
		watches[lits[1]] = append(watches[lits[1]], id)
	}
}

// propagate from trail position qhead; return true on conflict
func propagate(qhead int) bool {
	for qhead < len(trail) {
		l := trail[qhead]
		qhead++
		fl := -l // clauses watching -l are affected
		ws := watches[fl]
		keep := ws[:0]
		conflict := false
		for k := 0; k < len(ws); k++ {
			id := ws[k]
			c := cls[id]
			if c.del {
				continue // drop lazily
			}
			if conflict {
				keep = append(keep, id)
				continue
			}
			if c.lits[0] == fl {
				c.lits[0], c.lits[1] = c.lits[1], c.lits[0]
			}
			if value(c.lits[0]) == 1 {
				keep = append(keep, id)
				continue
			}
			moved := false
			for j := 2; j < len(c.lits); j++ {
				if value(c.lits[j]) != -1 {
					c.lits[1], c.lits[j] = c.lits[j], c.lits[1]
					watches[c.lits[1]] = append(watches[c.lits[1]], id)
					moved = true
					break
				}
			}
			if moved {
				continue
			}
			keep = append(keep, id)
			switch value(c.lits[0]) {
			case -1:
				conflict = true
			case 0:
				assign(c.lits[0])
			}
		}
		watches[fl] = keep
		if conflict {
			return true
		}
	}
	return false
}

func rup(lits []int) bool {
	trail = trail[:0]
	conflict := false
	for _, l := range lits {
		switch value(-l) {
		case -1:
			conflict = true // lemma is a tautology wrt assumptions
		case 0:
			assign(-l)
		}
	}
	if !conflict {
		for _, c := range cls {
			if c.del || len(c.lits) != 1 {
				continue
			}
			switch value(c.lits[0]) {
			case -1:
				conflict = true
			case 0:
				assign(c.lits[0])
			}
		}
	}
	if !conflict {
		conflict = propagate(0)
	}
	for _, l := range trail {
		val[abs(l)] = 0
	}
	return conflict
}

func readLits(fields []string) []int {
	var out []int
	for _, f := range fields {
		x, err := strconv.Atoi(f)
		if err != nil {
			panic(err)
		}
		if x == 0 {
			break
		}
		out = append(out, x)
	}
	return out
}

func main() {
	watches = map[int][]int{}
	f, _ := os.Open(os.Args[1])
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<26)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" || line[0] == 'c' {
			continue
		}
		if line[0] == 'p' {
			fs := strings.Fields(line)
			nv, _ = strconv.Atoi(fs[2])
			val = make([]int8, nv+1)
			continue
		}
		addClause(readLits(strings.Fields(line)))
	}
	g, _ := os.Open(os.Args[2])
	sc = bufio.NewScanner(g)
	sc.Buffer(make([]byte, 1<<20), 1<<26)
	lemmas, dels, empty := 0, 0, false
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" || line[0] == 'c' {
			continue
		}
		fs := strings.Fields(line)
		if fs[0] == "d" && len(os.Args) > 3 && os.Args[3] == "ignore-deletions" {
			continue
		}
		if fs[0] == "d" {
			lits := readLits(fs[1:])
			ids := index[key(lits)]
			if len(ids) > 0 {
				cls[ids[len(ids)-1]].del = true
				index[key(lits)] = ids[:len(ids)-1]
				dels++
			}
			continue
		}
		lits := readLits(fs)
		for _, l := range lits {
			if abs(l) > nv {
				fmt.Println("FAILED: literal out of range", l)
				os.Exit(1)
			}
		}
		if !rup(lits) {
			fmt.Printf("FAILED: lemma %d not RUP: %v\n", lemmas+1, lits)
			os.Exit(1)
		}
		lemmas++
		if len(lits) == 0 {
			empty = true
			break
		}
		addClause(lits)
	}
	if !empty {
		// accept if the empty clause is RUP from the final database
		if rup(nil) {
			empty = true
		}
	}
	if empty {
		fmt.Printf("VERIFIED: %d lemmas RUP, %d deletions, empty clause derived\n", lemmas, dels)
	} else {
		fmt.Printf("FAILED: %d lemmas checked but empty clause not derived\n", lemmas)
		os.Exit(1)
	}
}
