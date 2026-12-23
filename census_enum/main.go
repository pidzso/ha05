// census_enum: census of interval orders and their dimensions (second enumeration of Section 7).
// Usage: census_enum <maxn> [n]  -- counts for n = 1..maxn; with the second argument, also writes the twin-free
//        orders on n elements with their dimensions to census/twinfree-<n>.txt (run from the package folder).
// Route: all interval orders (with twins) on n points generated level by level as one-point
// extensions of all interval orders on n-1 points; a new point z gets a down-set D and up-set U
// from a superset of the necessary forms, the result is kept only if it is a poset whose element
// down-sets form a chain (= interval order). Isomorphism: canonical (l,r) multiset computed from
// the relation (ranks of distinct down-sets / up-sets); the relation is rebuilt from the key and
// compared, so the key is a complete invariant. Dimension: exact backtracking colouring of the
// critical pairs with per-colour transitive closure (reversible = acyclic), realizer verified.
package main

import (
	"bufio"
	"fmt"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"time"
)

const MAXN = 12

type Poset struct {
	n  int
	up [MAXN]uint16 // up[x] = set of y with x<y
}

func (p *Poset) down(x int) uint16 {
	var d uint16
	for y := 0; y < p.n; y++ {
		if p.up[y]>>uint(x)&1 == 1 {
			d |= 1 << uint(y)
		}
	}
	return d
}

func (p *Poset) lt(x, y int) bool { return p.up[x]>>uint(y)&1 == 1 }

func (p *Poset) isPoset() bool {
	for x := 0; x < p.n; x++ {
		if p.lt(x, x) {
			return false
		}
		for y := 0; y < p.n; y++ {
			if p.lt(x, y) {
				if p.lt(y, x) {
					return false
				}
				if p.up[y]&^p.up[x] != 0 { // transitivity
					return false
				}
			}
		}
	}
	return true
}

func subset(a, b uint16) bool { return a&^b == 0 }

func (p *Poset) isIntervalOrder() bool {
	ds := make([]uint16, p.n)
	for x := 0; x < p.n; x++ {
		ds[x] = p.down(x)
	}
	for x := 0; x < p.n; x++ {
		for y := 0; y < p.n; y++ {
			if !subset(ds[x], ds[y]) && !subset(ds[y], ds[x]) {
				return false
			}
		}
	}
	return true
}

// canonical key: sorted bytes l*16+r ; also returns twin-free flag
func (p *Poset) key() (string, bool) {
	n := p.n
	ds := make([]uint16, n)
	us := make([]uint16, n)
	for x := 0; x < n; x++ {
		ds[x] = p.down(x)
		us[x] = p.up[x]
	}
	dl := distinctSorted(ds, false)
	ul := distinctSorted(us, true)
	if len(dl) != len(ul) {
		panic("m mismatch")
	}
	l := make([]int, n)
	r := make([]int, n)
	for x := 0; x < n; x++ {
		l[x] = idx(dl, ds[x])
		r[x] = idx(ul, us[x])
	}
	// rebuild relation from (l,r): x<y iff r(x) < l(y)
	for x := 0; x < n; x++ {
		for y := 0; y < n; y++ {
			if (r[x] < l[y]) != p.lt(x, y) {
				panic("key does not determine relation")
			}
		}
	}
	b := make([]byte, n)
	for x := 0; x < n; x++ {
		b[x] = byte(l[x]*16 + r[x])
	}
	sort.Slice(b, func(i, j int) bool { return b[i] < b[j] })
	tf := true
	for i := 1; i < n; i++ {
		if b[i] == b[i-1] {
			tf = false
		}
	}
	return string(b), tf
}

func distinctSorted(s []uint16, desc bool) []uint16 {
	m := map[uint16]bool{}
	var out []uint16
	for _, v := range s {
		if !m[v] {
			m[v] = true
			out = append(out, v)
		}
	}
	sort.Slice(out, func(i, j int) bool {
		a, b := bits.OnesCount16(out[i]), bits.OnesCount16(out[j])
		if desc {
			return a > b
		}
		return a < b
	})
	for i := 1; i < len(out); i++ { // must be a chain
		if desc {
			if !subset(out[i], out[i-1]) {
				panic("upsets not a chain")
			}
		} else if !subset(out[i-1], out[i]) {
			panic("downsets not a chain")
		}
	}
	return out
}

func idx(s []uint16, v uint16) int {
	for i, w := range s {
		if w == v {
			return i
		}
	}
	panic("idx")
}

func fromKey(k string) *Poset {
	n := len(k)
	p := &Poset{n: n}
	for x := 0; x < n; x++ {
		for y := 0; y < n; y++ {
			if int(k[x]&15) < int(k[y]>>4) {
				p.up[x] |= 1 << uint(y)
			}
		}
	}
	return p
}

// level sets: elements grouped by rank of a chain-ordered family
func levelCandidates(n int, sets []uint16, desc bool) []uint16 {
	// returns candidate masks T = {x : rank(x) > k} U S, S subset of {rank==k}, k=-1..m-1 ; plus T=empty
	dl := distinctSorted(sets, desc)
	m := len(dl)
	rank := make([]int, n)
	for x := 0; x < n; x++ {
		rank[x] = idx(dl, sets[x])
	}
	seen := map[uint16]bool{}
	var out []uint16
	add := func(v uint16) {
		if !seen[v] {
			seen[v] = true
			out = append(out, v)
		}
	}
	add(0)
	for k := -1; k < m; k++ {
		var above, lev uint16
		for x := 0; x < n; x++ {
			if rank[x] > k {
				above |= 1 << uint(x)
			} else if rank[x] == k {
				lev |= 1 << uint(x)
			}
		}
		// all subsets of lev
		for s := lev; ; s = (s - 1) & lev {
			add(above | s)
			if s == 0 {
				break
			}
		}
	}
	return out
}

func extensions(p *Poset, emit func(*Poset)) {
	n := p.n
	ds := make([]uint16, n)
	for x := 0; x < n; x++ {
		ds[x] = p.down(x)
	}
	us := make([]uint16, n)
	copy(us, p.up[:n])
	// U: levels by down-set rank (ascending); D: levels by up-set rank (descending order of upsets)
	Ucands := levelCandidates(n, ds, false)
	Dcands := levelCandidates(n, us, false) // D = elements with the largest up-sets
	for _, D := range Dcands {
		for _, U := range Ucands {
			if D&U != 0 {
				continue
			}
			q := &Poset{n: n + 1}
			z := n
			for x := 0; x < n; x++ {
				q.up[x] = p.up[x]
				if D>>uint(x)&1 == 1 {
					q.up[x] |= 1 << uint(z)
				}
			}
			q.up[z] = U
			if !q.isPoset() || !q.isIntervalOrder() {
				continue
			}
			emit(q)
		}
	}
}

// ---------- dimension ----------

type state struct {
	above [3 + 2][MAXN]uint16 // per colour: strict "above" closure of P plus reversals
}

func criticalPairs(p *Poset) [][2]int {
	n := p.n
	var cp [][2]int
	for a := 0; a < n; a++ {
		da := p.down(a)
		for b := 0; b < n; b++ {
			if a == b || p.lt(a, b) || p.lt(b, a) {
				continue
			}
			if subset(da, p.down(b)) && subset(p.up[b], p.up[a]) {
				cp = append(cp, [2]int{a, b})
			}
		}
	}
	return cp
}

// add relation u<v to closure cl (n elements); returns false if it creates a cycle
func addRel(cl *[MAXN]uint16, n, u, v int) bool {
	if u == v || cl[v]>>uint(u)&1 == 1 {
		return false
	}
	add := cl[v] | 1<<uint(v)
	for x := 0; x < n; x++ {
		if x == u || cl[x]>>uint(u)&1 == 1 {
			cl[x] |= add
		}
	}
	return true
}

var nodes int64

func dimAtMost(p *Poset, d int) (bool, [][]int) {
	n := p.n
	cp := criticalPairs(p)
	var base [MAXN]uint16
	for x := 0; x < n; x++ {
		base[x] = p.up[x]
	}
	cls := make([][MAXN]uint16, d)
	for c := 0; c < d; c++ {
		cls[c] = base
	}
	var rec func(i, used int, cls [][MAXN]uint16) [][MAXN]uint16
	rec = func(i, used int, cls [][MAXN]uint16) [][MAXN]uint16 {
		nodes++
		if i == len(cp) {
			return cls
		}
		a, b := cp[i][0], cp[i][1]
		lim := used + 1
		if lim > d {
			lim = d
		}
		for c := 0; c < lim; c++ {
			nc := make([][MAXN]uint16, d)
			copy(nc, cls)
			if !addRel(&nc[c], n, b, a) {
				continue
			}
			nu := used
			if c == used {
				nu = used + 1
			}
			if r := rec(i+1, nu, nc); r != nil {
				return r
			}
		}
		return nil
	}
	res := rec(0, 0, cls)
	if res == nil {
		return false, nil
	}
	// build linear extensions by sorting on closure (topological: x before y if y in above[x])
	var Ls [][]int
	for c := 0; c < d; c++ {
		cl := res[c]
		L := make([]int, n)
		for x := range L {
			L[x] = x
		}
		// count of elements below x in closure gives a topological key (strict closure is acyclic)
		below := make([]int, n)
		for x := 0; x < n; x++ {
			for y := 0; y < n; y++ {
				if cl[y]>>uint(x)&1 == 1 {
					below[x]++
				}
			}
		}
		sort.SliceStable(L, func(i, j int) bool { return below[L[i]] < below[L[j]] })
		Ls = append(Ls, L)
	}
	if !verifyRealizer(p, Ls) {
		panic("realizer check failed")
	}
	return true, Ls
}

func verifyRealizer(p *Poset, Ls [][]int) bool {
	n := p.n
	pos := make([][]int, len(Ls))
	for i, L := range Ls {
		if len(L) != n {
			return false
		}
		pos[i] = make([]int, n)
		seen := make([]bool, n)
		for k, x := range L {
			if seen[x] {
				return false
			}
			seen[x] = true
			pos[i][x] = k
		}
		for x := 0; x < n; x++ {
			for y := 0; y < n; y++ {
				if p.lt(x, y) && pos[i][x] > pos[i][y] {
					return false
				}
			}
		}
	}
	for x := 0; x < n; x++ {
		for y := 0; y < n; y++ {
			if x != y && !p.lt(x, y) && !p.lt(y, x) {
				ok := false
				for i := range Ls {
					if pos[i][y] < pos[i][x] {
						ok = true
					}
				}
				if !ok {
					return false
				}
			}
		}
	}
	return true
}

func dimension(p *Poset, maxd int) int {
	for d := 1; d <= maxd; d++ {
		if ok, _ := dimAtMost(p, d); ok {
			return d
		}
	}
	return maxd + 1
}

func standard(k int) *Poset {
	p := &Poset{n: 2 * k}
	for i := 0; i < k; i++ {
		for j := 0; j < k; j++ {
			if i != j {
				p.up[i] |= 1 << uint(k+j)
			}
		}
	}
	return p
}

func main() {
	maxn, _ := strconv.Atoi(os.Args[1])
	dump := -1
	if len(os.Args) > 2 {
		dump, _ = strconv.Atoi(os.Args[2])
	}
	for k := 2; k <= 5; k++ {
		fmt.Printf("control S_%d dim=%d\n", k, dimension(standard(k), 5))
	}
	t0 := time.Now()
	level := map[string]bool{}
	p1 := &Poset{n: 1}
	k1, _ := p1.key()
	level[k1] = true
	report := func(n int, lv map[string]bool) {
		tf := 0
		hist := map[int]int{}
		var f *bufio.Writer
		if n == dump {
			fh, _ := os.Create(fmt.Sprintf("census/twinfree-%d.txt", n))
			defer fh.Close()
			f = bufio.NewWriter(fh)
			defer f.Flush()
		}
		for k := range lv {
			p := fromKey(k)
			_, twf := p.key()
			if !twf {
				continue
			}
			tf++
			d := dimension(p, 3)
			hist[d]++
			if d > 3 {
				fmt.Printf("  FOUND dim>=4 twin-free interval order n=%d key=%x\n", n, k)
			}
			if f != nil {
				fmt.Fprintf(f, "%x %d\n", k, d)
			}
		}
		fmt.Printf("n=%d all=%d twinfree=%d dims(twinfree)=%v t=%.1fs nodes=%d\n", n, len(lv), tf, hist, time.Since(t0).Seconds(), nodes)
	}
	report(1, level)
	for n := 2; n <= maxn; n++ {
		next := map[string]bool{}
		for k := range level {
			p := fromKey(k)
			extensions(p, func(q *Poset) {
				kq, _ := q.key()
				next[kq] = true
			})
		}
		level = next
		report(n, level)
	}
}
