import Folkman288.Defs
import Folkman272.Data.Tables

/-!
# Computable definitions for the graph G272

G272 is G288 minus a complete bipartite graph K_{8,8} (the graph G272 of the paper, with the certificate
`gr288/gr272_cert.txt.gz` of its supplement), with its vertices numbered `0, …, 271`.  The group of
order 64 is coded by the numbers `0, …, 63` with `^^^`.  There are 129 edge orbits and 574 triangle
orbits; every edge orbit `i` has a number `dOf i` and every triangle orbit `r` a weight `wOf r` (sums
of the numbers `d_e` and weights `w_T` of the certificate of the paper over the orbits).  Everything
here is plain Lean (no Mathlib) and is evaluated by the kernel.
-/

namespace F272

open F288 (fld Tri samePair third chi parTab)

/-! ## The graph -/

def mask272 : Nat := 2 ^ 272 - 1

/-- The neighborhood of `u` as a bit set (bit `v` is the entry `(u, v)` of the adjacency matrix). -/
def row (u : Nat) : Nat := (adjNat >>> (272 * u)) &&& mask272

/-- `adj u v`: `u, v < 272` and `u ~ v` in G272. -/
def adj (u v : Nat) : Bool := decide (u < 272) && decide (v < 272) && (row u).testBit v

def symCheck : Bool :=
  (List.range 272).all fun u => (List.range 272).all fun v => adj u v == adj v u

def irreflCheck : Bool := (List.range 272).all fun u => !adj u u

/-- The neighbors of `u`. -/
def nbList (u : Nat) : List Nat := (List.range 272).filter (adj u)

/-- The K4 test at the vertex `u` (as for G288). -/
def k4At (u : Nat) : Bool :=
  (nbList u).all fun v => !decide (u < v) ||
    (nbList u).all fun w => !adj v w || (row u &&& row v &&& row w == 0)

def k4Part (lo n : Nat) : Bool := (List.range' lo n).all k4At

/-! ## Edges, triangle orbits, weights -/

/-- The 129 edges `g · e_0, …, g · e_128` (18 bits each). -/
def edgeRow (g : Nat) : Nat := fld edgeTab (2322 * g) 2322
/-- The edge `g · e_i` of G272 (`g < 64`, `i < 129`) is `{edgeU g i, edgeW g i}`. -/
def edgeU (g i : Nat) : Nat := fld (edgeRow g) (18 * i) 9
def edgeW (g i : Nat) : Nat := fld (edgeRow g) (18 * i + 9) 9

def triAt (r : Nat) : Tri :=
  ⟨fld triPack (48 * r) 8, fld triPack (48 * r + 8) 8, fld triPack (48 * r + 16) 8,
   fld triPack (48 * r + 24) 8, fld triPack (48 * r + 32) 8, fld triPack (48 * r + 40) 8⟩

/-- The weight of the triangle orbit `r`. -/
def wOf (r : Nat) : Nat := fld wPack (32 * r) 32

/-- The number of the edge orbit `i`. -/
def dOf (i : Nat) : Nat := fld dPack (32 * i) 32

/-- The pairs `{a, b}`, `{p, q}`, `{r, s}` are the three edges of a triangle of G272. -/
def triOK (a b p q r s : Nat) : Bool :=
  adj a b && adj a (third a b p q) && adj b (third a b p q) &&
    ((samePair p q a (third a b p q) && samePair r s b (third a b p q)) ||
     (samePair p q b (third a b p q) && samePair r s a (third a b p q)))

/-- The lifted triangle `g · t` is a triangle of G272. -/
def liftOK (g : Nat) (t : Tri) : Bool :=
  triOK (edgeU (g ^^^ t.k1) t.i1) (edgeW (g ^^^ t.k1) t.i1)
        (edgeU (g ^^^ t.k2) t.i2) (edgeW (g ^^^ t.k2) t.i2)
        (edgeU (g ^^^ t.k3) t.i3) (edgeW (g ^^^ t.k3) t.i3)

def triBounds (t : Tri) : Bool :=
  decide (t.k1 < 64) && decide (t.k2 < 64) && decide (t.k3 < 64) &&
    decide (t.i1 < 129) && decide (t.i2 < 129) && decide (t.i3 < 129)

def triCheck : Bool := (List.range 574).all fun r => triBounds (triAt r)

/-- The lifted triangles `g · t` (for all 574 orbits `t`) are triangles of G272. -/
def triAtG (g : Nat) : Bool := (List.range 574).all fun r => liftOK g (triAt r)

def triPart (lo n : Nat) : Bool := (List.range' lo n).all triAtG

/-- Condition (ii) of Lemma 3 with strict inequality: `∑ d < 3 ∑ w`. -/
def budgetCheck : Bool :=
  decide (((List.range 129).map dOf).sum < 3 * ((List.range 574).map wOf).sum)

/-! ## Characters and cells -/

def orth64Check : Bool :=
  (List.range 64).all fun z =>
    ((List.range 64).map fun a => chi a z).sum == (if z == 0 then 64 else 0)

/-- The six ordered pairs of edges of the triangle orbit `t` with weight `w`: `(i, j, k, w)`. -/
def tri6 (t : Tri) (w : Nat) : List (Nat × Nat × Nat × Nat) :=
  [(t.i1, t.i2, t.k1 ^^^ t.k2, w), (t.i2, t.i1, t.k1 ^^^ t.k2, w),
   (t.i1, t.i3, t.k1 ^^^ t.k3, w), (t.i3, t.i1, t.k1 ^^^ t.k3, w),
   (t.i2, t.i3, t.k2 ^^^ t.k3, w), (t.i3, t.i2, t.k2 ^^^ t.k3, w)]

def contribs : List (Nat × Nat × Nat × Nat) := (List.range 574).flatMap fun r => tri6 (triAt r) (wOf r)

def slot2 (x : Nat) : List (Nat × Nat) := if x % 128 == 0 then [] else [(x % 128 - 1, x / 128)]

/-- The cells of the row `i` (78 bits per cell). -/
def cellRow (i : Nat) : Nat := cellRows.getD i 0

/-- The pairs `(k, w)` of the contributions `(i, j, k, w)` (data). -/
def cell (i j : Nat) : List (Nat × Nat) :=
  slot2 (fld (cellRow i) (78 * j) 39) ++ slot2 (fld (cellRow i) (78 * j + 39) 39)

def cellsPart (lo n : Nat) : Bool :=
  (List.range' lo n).all fun i =>
    (List.range 129).all fun j =>
      cell i j == (((contribs.filter fun c => c.1 == i).filter fun c => c.2.1 == j).map
        fun c => (c.2.2.1, c.2.2.2))

def cellSymCheck : Bool :=
  (List.range 129).all fun i => (List.range 129).all fun j => cell i j == cell j i

/-- Entry `(i, j)` of the block matrix for the character `a` (the matrix of Lemma 3 in block form). -/
def Bent (a i j : Nat) : Int :=
  (if i = j then 2 * (dOf i : Int) else 0) + 3 * ((cell i j).map fun kw => (kw.2 : Int) * chi a kw.1).sum

/-! ## Certificates

All arithmetic of the block checks is done with natural numbers (the kernel computes with `Nat`
much faster than with `Int`).  The certificate of a block is a 129 × 129 lower triangular integer
matrix `L` (a rounded Cholesky factor of `s² B_a` with `s = 2^8`); it is stored as `D = L + 2^23`,
row by row, 24 bits per entry, and `D i t = 2^23` above the diagonal. -/

/-- The base of the packed numbers, `2^64`. -/
def β : Nat := 18446744073709551616

/-- `∑ⱼ l[j] β^j`. -/
def packN : List Nat → Nat
  | [] => 0
  | v :: l => v + β * packN l

/-- The offset `h = 2^23` of the stored entries. -/
def hOff : Nat := 8388608

/-- Entry `(i, t)` of `D = L + 2^23` (row `i` of the data has `i + 1` fields of 24 bits). -/
def Dm (c : List Nat) (i t : Nat) : Nat := if t ≤ i then fld (c.getD i 0) (24 * t) 24 else 8388608

/-- Column `t` of `D`, packed. -/
def colV (c : List Nat) (t : Nat) : Nat := packN ((List.range 129).map fun j => Dm c j t)

/-- Row `i` of `D Dᵀ`, packed: `∑ₜ D i t · colV t`. -/
def prodP (c : List Nat) (i : Nat) : Nat := ((List.range 129).map fun t => Dm c i t * colV c t).sum

/-- Entry `(i, j)` of `D Dᵀ`, read off the packed row. -/
def Nent (c : List Nat) (i j : Nat) : Nat := fld (prodP c i) (64 * j) 64

/-- The row sums of `D`. -/
def Ssum (c : List Nat) (i : Nat) : Nat := ((List.range 129).map fun t => Dm c i t).sum

/-- The positive part of `Bent a i j`. -/
def Bp (a i j : Nat) : Nat :=
  (if i = j then 2 * dOf i else 0) +
    3 * ((cell i j).map fun kw => if parTab.testBit (a &&& kw.1) then 0 else kw.2).sum

/-- The negative part of `Bent a i j`. -/
def Bn (a i j : Nat) : Nat :=
  3 * ((cell i j).map fun kw => if parTab.testBit (a &&& kw.1) then kw.2 else 0).sum

/-- `s² = 2^16`. -/
def s2N : Nat := 65536

/-- `R = s² B_a - L Lᵀ` is `Pe - Qe` (as integers), where
`L Lᵀ = D Dᵀ - h (S_i + S_j) + 129 h²` with the row sums `S` of `D`. -/
def Pe (a : Nat) (c : List Nat) (i j : Nat) : Nat := s2N * Bp a i j + hOff * (Ssum c i + Ssum c j)
def Qe (a : Nat) (c : List Nat) (i j : Nat) : Nat := s2N * Bn a i j + Nent c i j + 129 * (hOff * hOff)

/-- Row `i` of `R` is diagonally dominant: `∑ⱼ |R i j| ≤ 2 R i i` (with `|P - Q| = (P - Q) + (Q - P)`
in truncated subtraction). -/
def rowOK (a : Nat) (c : List Nat) (i : Nat) : Bool :=
  decide (((List.range 129).map fun j => (Pe a c i j - Qe a c i j) + (Qe a c i j - Pe a c i j)).sum ≤
    2 * (Pe a c i i - Qe a c i i))

def blockPart (a : Nat) (c : List Nat) (lo n : Nat) : Bool := (List.range' lo n).all (rowOK a c)

end F272
