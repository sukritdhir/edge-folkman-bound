import Folkman288.Data.Tables

/-!
# Computable definitions

Everything in this file is plain Lean (no Mathlib) and is evaluated by the kernel in the checks of
`Checks.lean` and `Blocks/*.lean`.  Vertices of G288 are the numbers `0, …, 287`; the 2-group of order 256
is coded by the numbers `0, …, 255` with `^^^` (bitwise xor) as the group operation.
-/

namespace F288

/-- The bits `off, …, off + w - 1` of `N`. -/
def fld (N off w : Nat) : Nat := (N >>> off) % 2 ^ w

/-! ## The graph -/

def mask288 : Nat := 2 ^ 288 - 1

/-- The neighborhood of `u` as a bit set (bit `v` is the entry `(u, v)` of the adjacency matrix). -/
def row (u : Nat) : Nat := (adjNat >>> (288 * u)) &&& mask288

/-- `adj u v`: `u, v < 288` and `u ~ v` in G288. -/
def adj (u v : Nat) : Bool := decide (u < 288) && decide (v < 288) && (row u).testBit v

def symCheck : Bool :=
  (List.range 288).all fun u => (List.range 288).all fun v => adj u v == adj v u

def irreflCheck : Bool := (List.range 288).all fun u => !adj u u

/-- The neighbors of `u`. -/
def nbList (u : Nat) : List Nat := (List.range 288).filter (adj u)

/-- The K4 test at the vertex `u`: for every neighbor `v > u` of `u` and every common neighbor `w` of `u`
and `v`, the neighborhoods of `u`, `v` and `w` are disjoint. -/
def k4At (u : Nat) : Bool :=
  (nbList u).all fun v => !decide (u < v) ||
    (nbList u).all fun w => !adj v w || (row u &&& row v &&& row w == 0)

/-- The K4 test at the vertices `lo, …, lo + n - 1` (the kernel checks it in parts). -/
def k4Part (lo n : Nat) : Bool := (List.range' lo n).all k4At

/-! ## Edges, triangle orbits and the lifted triangles -/

/-- The 36 edges `g · e_0, …, g · e_35` (18 bits each). -/
def edgeRow (g : Nat) : Nat := fld edgeTab (648 * g) 648
/-- The edge `g · e_i` of G288 (`g < 256`, `i < 36`) is `{edgeU g i, edgeW g i}`. -/
def edgeU (g i : Nat) : Nat := fld (edgeRow g) (18 * i) 9
def edgeW (g i : Nat) : Nat := fld (edgeRow g) (18 * i + 9) 9

/-- A triangle orbit: its three edges are `k1 · e_i1`, `k2 · e_i2`, `k3 · e_i3`. -/
structure Tri where
  k1 : Nat
  i1 : Nat
  k2 : Nat
  i2 : Nat
  k3 : Nat
  i3 : Nat

def triAt (r : Nat) : Tri :=
  ⟨fld triPack (48 * r) 8, fld triPack (48 * r + 8) 8, fld triPack (48 * r + 16) 8,
   fld triPack (48 * r + 24) 8, fld triPack (48 * r + 32) 8, fld triPack (48 * r + 40) 8⟩

/-- The 168 triangle orbits. -/
def triList : List Tri := (List.range 168).map triAt

def samePair (a b c d : Nat) : Bool := (a == c && b == d) || (a == d && b == c)

/-- The end of the pair `{p, q}` that is not `a` or `b` (when `{p, q}` meets `{a, b}`). -/
def third (a b p q : Nat) : Nat := if (p == a || p == b) then q else p

/-- The pairs `{a, b}`, `{p, q}`, `{r, s}` are the three edges of a triangle of G288. -/
def triOK (a b p q r s : Nat) : Bool :=
  adj a b && adj a (third a b p q) && adj b (third a b p q) &&
    ((samePair p q a (third a b p q) && samePair r s b (third a b p q)) ||
     (samePair p q b (third a b p q) && samePair r s a (third a b p q)))

/-- The lifted triangle `g · t` is a triangle of G288. -/
def liftOK (g : Nat) (t : Tri) : Bool :=
  triOK (edgeU (g ^^^ t.k1) t.i1) (edgeW (g ^^^ t.k1) t.i1)
        (edgeU (g ^^^ t.k2) t.i2) (edgeW (g ^^^ t.k2) t.i2)
        (edgeU (g ^^^ t.k3) t.i3) (edgeW (g ^^^ t.k3) t.i3)

def triBounds (t : Tri) : Bool :=
  decide (t.k1 < 256) && decide (t.k2 < 256) && decide (t.k3 < 256) &&
    decide (t.i1 < 36) && decide (t.i2 < 36) && decide (t.i3 < 36)

def triCheck : Bool := triList.length == 168 && triList.all triBounds

/-- The lifted triangles `g · t` (for all 168 orbits `t`) are triangles of G288. -/
def triAtG (g : Nat) : Bool := triList.all (liftOK g)

/-- The lifted triangles for `lo ≤ g < lo + n` (the kernel checks them in parts). -/
def triPart (lo n : Nat) : Bool := (List.range' lo n).all triAtG

/-! ## Characters of the group -/

/-- The parity of the number of one bits among the low eight bits of `n`. -/
def par8 (n : Nat) : Bool :=
  n.testBit 0 ^^ n.testBit 1 ^^ n.testBit 2 ^^ n.testBit 3 ^^
    n.testBit 4 ^^ n.testBit 5 ^^ n.testBit 6 ^^ n.testBit 7

def parCheck : Bool := (List.range 256).all fun n => parTab.testBit n == par8 n

/-- The character `χ_a` of `(Z/2)^8` evaluated at `k`. -/
def chi (a k : Nat) : Int := if parTab.testBit (a &&& k) then -1 else 1

def orthCheck : Bool :=
  (List.range 256).all fun z =>
    ((List.range 256).map fun a => chi a z).sum == (if z == 0 then 256 else 0)

/-! ## The block matrices -/

/-- For every triangle orbit, the six ordered pairs of its edges: `(i, j, k)` stands for the pair of edge
orbits `(i, j)` at relative position `k`. -/
def contribs : List (Nat × Nat × Nat) :=
  triList.flatMap fun t =>
    [(t.i1, t.i2, t.k1 ^^^ t.k2), (t.i2, t.i1, t.k1 ^^^ t.k2),
     (t.i1, t.i3, t.k1 ^^^ t.k3), (t.i3, t.i1, t.k1 ^^^ t.k3),
     (t.i2, t.i3, t.k2 ^^^ t.k3), (t.i3, t.i2, t.k2 ^^^ t.k3)]

def slot (x : Nat) : List Nat := if x == 0 then [] else [x - 1]

/-- The group elements `k` of the contributions `(i, j, k)` (data). -/
def cell (i j : Nat) : List Nat :=
  slot (fld cellPack (18 * (36 * i + j)) 9) ++ slot (fld cellPack (18 * (36 * i + j) + 9) 9)

def cellsCheck : Bool :=
  (List.range 36).all fun i =>
    (List.range 36).all fun j =>
      cell i j == (((contribs.filter fun c => c.1 == i).filter fun c => c.2.1 == j).map fun c => c.2.2)

/-- Entry `(i, j)` of the block matrix for the character `a`. -/
def Bent (a i j : Nat) : Int := (if i = j then 37 else 0) + 4 * ((cell i j).map (chi a)).sum

/-! ## Certificates -/

def dot : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

def decRow : Nat → Nat → List Int
  | 0, _ => []
  | k + 1, N => (((N % 65536 : Nat) : Int) - 32768) :: decRow k (N / 65536)

def decL : Nat → Nat → Nat → List (List Int)
  | 0, _, _ => []
  | r + 1, len, N => decRow len N :: decL r (len + 1) (N / 65536 ^ len)

/-- The rounded Cholesky factor packed in `c`: rows of lengths `1, …, 36`. -/
def Lof (c : Nat) : List (List Int) := decL 36 1 c

def mapI {α β : Type} (f : Nat → α → β) : Nat → List α → List β
  | _, [] => []
  | n, a :: l => f n a :: mapI f (n + 1) l

def s2 : Int := 1048576

/-- The remainder `s² B_a - L Lᵀ`. -/
def Rmat (a : Nat) (L : List (List Int)) : List (List Int) :=
  mapI (fun i Li => mapI (fun j Lj => s2 * Bent a i j - dot Li Lj) 0 L) 0 L

def absSum (l : List Int) : Int := (l.map fun v => (v.natAbs : Int)).sum

def colAbs (M : List (List Int)) (i : Nat) : Int := (M.map fun r => ((r.getD i 0).natAbs : Int)).sum

/-- Diagonal dominance (row and column sums) of the 36 × 36 matrix `M`. -/
def ddOK (M : List (List Int)) : Bool :=
  (List.range 36).all fun i =>
    decide (absSum (M.getD i []) + colAbs M i ≤ 4 * (M.getD i []).getD i 0)

def blockOK (a c : Nat) : Bool :=
  (Lof c).length == 36 && (Lof c).all (fun r => decide (r.length ≤ 36)) && ddOK (Rmat a (Lof c))

end F288
