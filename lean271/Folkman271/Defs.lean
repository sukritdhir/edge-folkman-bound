import Folkman288.Defs
import Folkman271.Data.Tables
import Folkman271.Data.Cells

/-!
# Computable definitions for the graph G271

G271 is G288 minus 17 vertices (the graph G271 of the paper, with the certificate `gr288/gr271_cert.txt.gz`
of its supplement), with its vertices numbered `0, …, 270`.  An automorphism `g` of order 12 acts on it,
and its nontrivial powers fix no edge: the 8196 edges are the edges `g^m · e_i` (`m < 12`, `i < 683`).
The cyclic group `⟨g⟩` is coded by the numbers `0, …, 11` with addition mod 12.  There are 3031 triangle
orbits; every edge orbit `i` has a number `dOf i` and every triangle orbit `r` a weight `wOf r` (sums of
the numbers `d_e` and weights `w_T` of the certificate of the paper over the orbits).  Everything here is
plain Lean (no Mathlib) and is evaluated by the kernel.
-/

namespace F271

open F288 (fld Tri samePair third)

/-! ## The graph -/

def mask271 : Nat := 2 ^ 271 - 1

/-- The neighborhood of `u` as a bit set (bit `v` is the entry `(u, v)` of the adjacency matrix). -/
def row (u : Nat) : Nat := (adjNat >>> (271 * u)) &&& mask271

/-- `adj u v`: `u, v < 271` and `u ~ v` in G271. -/
def adj (u v : Nat) : Bool := decide (u < 271) && decide (v < 271) && (row u).testBit v

def symCheck : Bool :=
  (List.range 271).all fun u => (List.range 271).all fun v => adj u v == adj v u

def irreflCheck : Bool := (List.range 271).all fun u => !adj u u

/-- The neighbors of `u`. -/
def nbList (u : Nat) : List Nat := (List.range 271).filter (adj u)

/-- The K4 test at the vertex `u` (as for G288). -/
def k4At (u : Nat) : Bool :=
  (nbList u).all fun v => !decide (u < v) ||
    (nbList u).all fun w => !adj v w || (row u &&& row v &&& row w == 0)

def k4Part (lo n : Nat) : Bool := (List.range' lo n).all k4At

/-! ## Edges, triangle orbits, weights -/

/-- The edge `g^m · e_i` of G271 (`m < 12`, `i < 683`) is `{edgeU m i, edgeW m i}`. -/
def edgeU (m i : Nat) : Nat := fld edgeTab (18 * (683 * m + i)) 9
def edgeW (m i : Nat) : Nat := fld edgeTab (18 * (683 * m + i) + 9) 9

/-- The triangle orbit `r`: its three edges are `g^k1 · e_i1`, `g^k2 · e_i2`, `g^k3 · e_i3`. -/
def triAt (r : Nat) : Tri :=
  ⟨fld triPack (72 * r) 12, fld triPack (72 * r + 12) 12, fld triPack (72 * r + 24) 12,
   fld triPack (72 * r + 36) 12, fld triPack (72 * r + 48) 12, fld triPack (72 * r + 60) 12⟩

/-- The weight of the triangle orbit `r`. -/
def wOf (r : Nat) : Nat := fld wPack (21 * r) 21

/-- The number of the edge orbit `i`. -/
def dOf (i : Nat) : Nat := fld dPack (32 * i) 32

/-- The pairs `{a, b}`, `{p, q}`, `{r, s}` are the three edges of a triangle of G271. -/
def triOK (a b p q r s : Nat) : Bool :=
  adj a b && adj a (third a b p q) && adj b (third a b p q) &&
    ((samePair p q a (third a b p q) && samePair r s b (third a b p q)) ||
     (samePair p q b (third a b p q) && samePair r s a (third a b p q)))

/-- The group operation of `Z/12`. -/
def gadd (g m : Nat) : Nat := (g + m) % 12

/-- The lifted triangle `g · t` is a triangle of G271. -/
def liftOK (g : Nat) (t : Tri) : Bool :=
  triOK (edgeU (gadd g t.k1) t.i1) (edgeW (gadd g t.k1) t.i1)
        (edgeU (gadd g t.k2) t.i2) (edgeW (gadd g t.k2) t.i2)
        (edgeU (gadd g t.k3) t.i3) (edgeW (gadd g t.k3) t.i3)

def triBounds (t : Tri) : Bool :=
  decide (t.k1 < 12) && decide (t.k2 < 12) && decide (t.k3 < 12) &&
    decide (t.i1 < 683) && decide (t.i2 < 683) && decide (t.i3 < 683)

def triCheck : Bool := (List.range 3031).all fun r => triBounds (triAt r)

/-- The lifted triangles `g · t` (for all 3031 orbits `t`) are triangles of G271. -/
def triAtG (g : Nat) : Bool := (List.range 3031).all fun r => liftOK g (triAt r)

/-- Condition (ii) of Lemma 3 with strict inequality: `∑ d < 3 ∑ w`. -/
def budgetCheck : Bool :=
  decide (((List.range 683).map dOf).sum < 3 * ((List.range 3031).map wOf).sum)

/-! ## Contributions and cells

Every ordered pair `(a, b)` of edges of a triangle orbit `t` with weight `w` contributes the entry
`3 w ξ^e` to the entry `(i_a, i_b)` of the blocks of the matrix of Lemma 3, where `e = k_b - k_a mod 12`.
It is coded by the number `i_b + 1024 e + 16384 w + 2^36 i_a`. -/

/-- The code of the contribution of the ordered pair `(k_a, i_a)`, `(k_b, i_b)` with weight `w`. -/
def ccode (ka ia kb ib w : Nat) : Nat := ib + 1024 * ((kb + 12 - ka) % 12) + 16384 * w + 2 ^ 36 * ia

/-- The six ordered pairs of edges of the triangle orbit `t` with weight `w`. -/
def tri6 (t : Tri) (w : Nat) : List Nat :=
  [ccode t.k1 t.i1 t.k2 t.i2 w, ccode t.k2 t.i2 t.k1 t.i1 w,
   ccode t.k1 t.i1 t.k3 t.i3 w, ccode t.k3 t.i3 t.k1 t.i1 w,
   ccode t.k2 t.i2 t.k3 t.i3 w, ccode t.k3 t.i3 t.k2 t.i2 w]

def contribs : List Nat := (List.range 3031).flatMap fun r => tri6 (triAt r) (wOf r)

/-- The cells (contributions without the row) of the rows `57 a, …, 57 a + 56` (data). -/
def cellsOf (a : Nat) : List (List Nat) :=
  match a with
  | 0 => cells0 | 1 => cells1 | 2 => cells2 | 3 => cells3 | 4 => cells4 | 5 => cells5
  | 6 => cells6 | 7 => cells7 | 8 => cells8 | 9 => cells9 | 10 => cells10 | 11 => cells11
  | _ => []

/-- The cells of the row `57 a + k` are the contributions with first index `57 a + k`, in order. -/
def cellsOK (a : Nat) : Bool :=
  (List.range 57).all fun k => (cellsOf a).getD k [] ==
    ((contribs.filter fun c => c >>> 36 / 57 == a).filter fun c => c >>> 36 == 57 * a + k).map
      (· % 2 ^ 36)

end F271
