// census_matrices: exhaustive dimension census of twin-free interval orders on n points.
//
// Twin-free interval orders on n points, up to isomorphism, are in bijection with binary
// upper-triangular k x k matrices (any k) of weight n with no zero row and no zero column
// (canonical representation: element = interval [i,j] for a 1 in cell (i,j); x<y iff j_x < i_y).
// Dimension is unchanged by adding twins once dim >= 2, so a smallest 4-dimensional interval
// order is twin-free.
//
// dim<=3 test: 3-colour the critical pairs so that each colour class is reversible
// (P plus reversals acyclic), by backtracking with transitive-closure bitsets.
//
// Usage: census_matrices census <n> [noKplus1] -- count posets by dimension (<=3 or 4+), optionally only
//                                                posets with no induced (noKplus1)+1, e.g. 4 for C(2)
//        census_matrices control              -- validation on S_2..S_5 and counts of the matrices for n <= 8;
//        census_matrices control big          -- also Kezdy 45 and the 40-point order (slow for this backtracker)
package main

import (
	"fmt"
	"math/bits"
	"os"
	"strconv"
	"time"
)

type Poset struct {
	n  int
	up []uint64 // up[x] = set of y with x<y
}

func (p *Poset) lt(x, y int) bool { return p.up[x]>>uint(y)&1 == 1 }

func fromIntervals(L, R []int) *Poset {
	n := len(L)
	p := &Poset{n: n, up: make([]uint64, n)}
	for x := 0; x < n; x++ {
		for y := 0; y < n; y++ {
			if R[x] < L[y] {
				p.up[x] |= 1 << uint(y)
			}
		}
	}
	return p
}

func (p *Poset) down(x int) uint64 {
	var d uint64
	for z := 0; z < p.n; z++ {
		if p.lt(z, x) {
			d |= 1 << uint(z)
		}
	}
	return d
}

func criticalPairs(p *Poset) [][2]int {
	n := p.n
	dn := make([]uint64, n)
	for x := 0; x < n; x++ {
		dn[x] = p.down(x)
	}
	var cp [][2]int
	for a := 0; a < n; a++ {
		for b := 0; b < n; b++ {
			if a == b || p.lt(a, b) || p.lt(b, a) {
				continue
			}
			if dn[a]&^dn[b] == 0 && p.up[b]&^p.up[a] == 0 {
				cp = append(cp, [2]int{a, b})
			}
		}
	}
	return cp
}

// maxMplus1: largest m with an induced m+1
func maxMplus1(p *Poset) int {
	n := p.n
	// height via longest chain inside incomparability set of y
	best := 0
	order := make([]int, 0, n)
	// topological order: by size of down-set
	dsz := make([]int, n)
	for x := 0; x < n; x++ {
		dsz[x] = bits.OnesCount64(p.down(x))
	}
	for s := 0; s <= n; s++ {
		for x := 0; x < n; x++ {
			if dsz[x] == s {
				order = append(order, x)
			}
		}
	}
	h := make([]int, n)
	for y := 0; y < n; y++ {
		for _, x := range order {
			h[x] = 0
			if x == y || p.lt(x, y) || p.lt(y, x) {
				continue
			}
			m := 0
			for _, z := range order {
				if z == x {
					break
				}
				if h[z] > m && p.lt(z, x) {
					m = h[z]
				}
			}
			h[x] = m + 1
			if h[x] > best {
				best = h[x]
			}
		}
	}
	return best
}

type colourer struct {
	n     int
	cp    [][2]int
	k     int
	reach [][][]uint64 // reach[depth][c][x] = strict up-closure in class c
	nodes int64
}

func dimLE(p *Poset, k int) (bool, int64) {
	cp := criticalPairs(p)
	if len(cp) == 0 {
		return true, 0
	}
	c := &colourer{n: p.n, cp: cp, k: k}
	c.reach = make([][][]uint64, len(cp)+1)
	for d := range c.reach {
		c.reach[d] = make([][]uint64, k)
		for col := 0; col < k; col++ {
			c.reach[d][col] = make([]uint64, p.n)
		}
	}
	for col := 0; col < k; col++ {
		copy(c.reach[0][col], p.up)
	}
	ok := c.rec(0, 0)
	return ok, c.nodes
}

func (c *colourer) rec(i int, used int) bool {
	c.nodes++
	if i == len(c.cp) {
		return true
	}
	a, b := c.cp[i][0], c.cp[i][1]
	lim := used + 1
	if lim > c.k {
		lim = c.k
	}
	for col := 0; col < lim; col++ {
		r := c.reach[i][col]
		// adding b<a: cyclic iff a <= b already (a==b impossible), i.e. b in reach[a]
		if r[a]>>uint(b)&1 == 1 {
			continue
		}
		for cc := 0; cc < c.k; cc++ {
			copy(c.reach[i+1][cc], c.reach[i][cc])
		}
		nr := c.reach[i+1][col]
		newUp := nr[a] | (1 << uint(a))
		for u := 0; u < c.n; u++ {
			if u == b || nr[u]>>uint(b)&1 == 1 {
				nr[u] |= newUp
			}
		}
		nu := used
		if col == used {
			nu = used + 1
		}
		if c.rec(i+1, nu) {
			return true
		}
	}
	return false
}

// ---------- enumeration of binary Fishburn matrices ----------
type enumerator struct {
	n, k    int
	L, R    []int
	rowHas  []bool
	cb      func(L, R []int)
	count   int64
}

func (e *enumerator) col(j int, w int) {
	// columns 0..j-1 done, weight w used
	if j == e.k {
		if w != e.n {
			return
		}
		for i := 0; i < e.k; i++ {
			if !e.rowHas[i] {
				return
			}
		}
		e.count++
		e.cb(e.L, e.R)
		return
	}
	remCols := e.k - j
	if e.n-w < remCols {
		return
	}
	// rows 0..j-1 that are empty must be filled in some column >= j; rows < j still empty
	// can be filled by this or later columns; no prune beyond weight.
	// choose nonempty subset S of rows 0..j for column j
	for S := uint64(1); S < 1<<uint(j+1); S++ {
		c := bits.OnesCount64(S)
		if w+c+(remCols-1) > e.n {
			continue
		}
		// row j must eventually be nonempty: it can only use columns >= j; fine.
		// prune: row i<j empty and not in S, can still be filled later (columns > j) -> ok
		saved := make([]bool, j+1)
		for i := 0; i <= j; i++ {
			saved[i] = e.rowHas[i]
			if S>>uint(i)&1 == 1 {
				e.rowHas[i] = true
				e.L = append(e.L, i)
				e.R = append(e.R, j)
			}
		}
		e.col(j+1, w+c)
		e.L = e.L[:len(e.L)-c]
		e.R = e.R[:len(e.R)-c]
		for i := 0; i <= j; i++ {
			e.rowHas[i] = saved[i]
		}
	}
}

func census(n int, forb int) {
	t0 := time.Now()
	var total, kept, dim4 int64
	var maxNodes int64
	for k := 1; k <= n; k++ {
		e := &enumerator{n: n, k: k, rowHas: make([]bool, k)}
		e.cb = func(L, R []int) {
			total++
			p := fromIntervals(L, R)
			if forb > 0 && maxMplus1(p) >= forb {
				return
			}
			kept++
			ok, nodes := dimLE(p, 3)
			if nodes > maxNodes {
				maxNodes = nodes
			}
			if !ok {
				dim4++
				if dim4 <= 5 {
					fmt.Println("dim>=4:", L, R)
				}
			}
		}
		e.col(0, 0)
	}
	fmt.Printf("n=%d forbid=%d+1: twin-free interval orders=%d tested=%d dim>=4: %d maxNodes=%d (%.1fs)\n",
		n, forb, total, kept, dim4, maxNodes, time.Since(t0).Seconds())
}

func standard(m int) *Poset {
	p := &Poset{n: 2 * m, up: make([]uint64, 2*m)}
	for i := 0; i < m; i++ {
		for j := 0; j < m; j++ {
			if i != j {
				p.up[i] |= 1 << uint(m+j)
			}
		}
	}
	return p
}

func control() {
	for m := 2; m <= 5; m++ {
		p := standard(m)
		a, _ := dimLE(p, m-1)
		b, _ := dimLE(p, m)
		fmt.Printf("S_%d: dim<=%d %v (want false), dim<=%d %v (want true)\n", m, m-1, a, m, b)
	}
	if len(os.Args) < 3 {
		countOnly()
		return
	}
	// Kezdy 45 (slow for this backtracker; run with "control big")
	var L, R []int
	rem := map[[2]int]bool{{8, 9}: true, {9, 10}: true, {10, 11}: true, {20, 21}: true, {21, 22}: true, {22, 23}: true}
	for a := 1; a <= 30; a++ {
		for b := 1; b <= 30; b++ {
			if (b-a == 1 || b-a == 8) && !rem[[2]int{a, b}] {
				L = append(L, a)
				R = append(R, b)
			}
		}
	}
	p := fromIntervals(L, R)
	t := time.Now()
	a, nd := dimLE(p, 3)
	b, _ := dimLE(p, 4)
	fmt.Printf("Kezdy45 n=%d m+1=%d: dim<=3 %v (want false, nodes %d, %.1fs), dim<=4 %v (want true)\n", p.n, maxMplus1(p), a, nd, time.Since(t).Seconds(), b)
	T := [][2]int{{1, 4}, {2, 5}, {3, 6}, {4, 10}, {5, 8}, {5, 11}, {6, 9}, {6, 12}, {8, 11}, {8, 14}, {9, 12}, {9, 15}, {10, 13}, {10, 16}, {11, 14}, {11, 17}, {12, 15}, {12, 18}, {13, 16}, {13, 19}, {14, 17}, {14, 20}, {15, 18}, {15, 21}, {16, 19}, {16, 22}, {17, 20}, {18, 21}, {18, 24}, {19, 22}, {19, 25}, {20, 23}, {20, 26}, {21, 24}, {22, 25}, {23, 26}, {24, 27}, {25, 28}, {26, 29}, {27, 30}}
	L, R = nil, nil
	for _, iv := range T {
		L = append(L, iv[0])
		R = append(R, iv[1])
	}
	p = fromIntervals(L, R)
	t = time.Now()
	a, nd = dimLE(p, 3)
	b, _ = dimLE(p, 4)
	fmt.Printf("T40 n=%d m+1=%d: dim<=3 %v (want false, nodes %d, %.1fs), dim<=4 %v (want true)\n", p.n, maxMplus1(p), a, nd, time.Since(t).Seconds(), b)
}

func countOnly() {
	// counts of twin-free interval orders (binary Fishburn matrices), small n
	for n := 1; n <= 8; n++ {
		var c int64
		for k := 1; k <= n; k++ {
			e := &enumerator{n: n, k: k, rowHas: make([]bool, k)}
			e.cb = func(L, R []int) {}
			e.col(0, 0)
			c += e.count
		}
		fmt.Printf("binary Fishburn matrices weight %d: %d\n", n, c)
	}
}

func main() {
	if len(os.Args) < 2 {
		fmt.Println("usage")
		return
	}
	switch os.Args[1] {
	case "control":
		control()
	case "census":
		n, _ := strconv.Atoi(os.Args[2])
		f := 0
		if len(os.Args) > 3 {
			f, _ = strconv.Atoi(os.Args[3])
		}
		census(n, f)
	}
}
