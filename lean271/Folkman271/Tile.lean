import Folkman271.Defs

/-!
# The tile checks of the six block certificates

Fix a block certificate with `n` coordinates (`n = 1, 2, 4`).  The rows are split into 12 groups of 57
(`57 a, …, 57 a + 56`, the last group has 56 rows).  The data of a group is a list of numbers, one for
each `t < 57 a + 57`: after a 32-bit tag, it holds 24-bit fields `D = L + 2^23` (`L` the entries of the
factor), field `n k + r` for the row `57 a + k` and the coordinate `r`.

The check of the tile `(a, b)` (the rows of group `a` against the columns of group `b`) computes, for
every row, the packed number `∑ₜ (∑ᵣ D X^r) · (∑_{column s} (∑ᵣ' D' X^(n-1-r')) Y^s + offB · Y^K)` in base
`X = 2^64` (blocks of `q = 2n - 1` digits, `Y = X^q`): the digits are the sums `∑ₜ ∑_{r - r' = δ} D D'`.
The same with the zero row (all `D = 2^23`) and the zero column (the block `K`) give the corrections
for the offsets.  Then it adds up the absolute values `|P - Q|` of the coordinates of
`R = s² B - L L*` and compares the sum with the bound `U`, and on the diagonal tiles it checks
`R⁰ᵢᵢ ≥ Dl`.

Everything is written with explicit recursors so that the kernel evaluates it quickly; the files
`TileSpec.lean` and `Packing.lean` prove what it computes.
-/

noncomputable section

namespace F271

/-! ## Recursion helpers -/

/-- `∑_{k < n} f k`. -/
def natSum (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (f k)) n

/-- `∀ k < n, p k`. -/
def natAll (p : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => ih && p k) n

/-- `∑_{t < min |la| |lb|} f la[t] lb[t]`. -/
def zipSum (f : Nat → Nat → Nat) : List Nat → List Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun xa _ ih lb => List.rec (motive := fun _ => Nat) 0 (fun xb tb _ => Nat.add (f xa xb) (ih tb)) lb)

/-- `∑_{x ∈ l} f x`. -/
def lsum (f : Nat → Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ ih => Nat.add (f x) ih) l

/-- The element `m` of a list (default `0`). -/
def nthN (l : List Nat) (m : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun a _ ih m => Nat.rec (motive := fun _ => Nat) a (fun k _ => ih k) m) l m

/-- The element `m` of a list of lists (default `[]`). -/
def nthL (l : List (List Nat)) (m : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun a _ ih m => Nat.rec (motive := fun _ => List Nat) a (fun k _ => ih k) m) l m

/-- The element `m` of a list of lists of lists (default `[]`). -/
def nthLL (l : List (List (List Nat))) (m : Nat) : List (List Nat) :=
  List.rec (motive := fun _ => Nat → List (List Nat)) (fun _ => [])
    (fun a _ ih m => Nat.rec (motive := fun _ => List (List Nat)) a (fun k _ => ih k) m) l m

/-! ## Packed arithmetic -/

/-- The base `X = 2^64` of the packed numbers. -/
def X : Nat := 18446744073709551616

/-- The offset `2^23` of the stored entries. -/
def OFF : Nat := 8388608

/-- The field `k` (24 bits) of `y`. -/
def f24 (y k : Nat) : Nat := Nat.mod (Nat.shiftRight y (Nat.mul 24 k)) 16777216

/-- A block certificate: `n` coordinates, `q = 2n - 1` digits per block, `s² = s2`; bit `n e + m` of `pp`
(of `pn`) says that the coordinate `m` of `ξ^e` is `1` (is `-1`); `pos m` (`neg m`) are the digits
`p = δ + n - 1` such that the coordinate `m` of `ξ^δ` is `1` (is `-1`). -/
structure Cfg where
  n : Nat
  q : Nat
  s2 : Nat
  pp : Nat
  pn : Nat
  pos : List (List Nat)
  neg : List (List Nat)

/-- `∑_{r<n} f24 y r · X^r`. -/
def mulB (c : Cfg) (y : Nat) : Nat := natSum (fun r => Nat.mul (f24 y r) (Nat.pow X r)) c.n

/-- `∑_{r<n} f24 y r · X^(n-1-r)`. -/
def colB (c : Cfg) (y : Nat) : Nat :=
  natSum (fun r => Nat.mul (f24 y r) (Nat.pow X (Nat.sub (Nat.sub c.n 1) r))) c.n

/-- `∑_{r<n} 2^23 X^r` (the block of a zero row or column). -/
def offB (c : Cfg) : Nat := natSum (fun r => Nat.mul OFF (Nat.pow X r)) c.n

/-- The packed column of the `K` rows of `y` (and the zero column at block `K`). -/
def pieceC (c : Cfg) (K y : Nat) : Nat :=
  Nat.add (natSum (fun s => Nat.shiftLeft (colB c (Nat.shiftRight y (Nat.mul (Nat.mul 24 c.n) s)))
      (Nat.mul (Nat.mul 64 c.q) s)) K)
    (Nat.shiftLeft (offB c) (Nat.mul (Nat.mul 64 c.q) K))

/-- The packed products of the row `k` of `la` with the columns of `lb`. -/
def rowAcc (c : Cfg) (K k : Nat) (la lb : List Nat) : Nat :=
  zipSum (fun xa xb => Nat.mul (mulB c (Nat.shiftRight xa (Nat.add 32 (Nat.mul (Nat.mul 24 c.n) k))))
    (pieceC c K (Nat.shiftRight xb 32))) la lb

/-- The packed products of the zero row with the columns of `lb`. -/
def zAcc (c : Cfg) (K : Nat) (la lb : List Nat) : Nat :=
  Nat.mul (offB c) (zipSum (fun _ xb => pieceC c K (Nat.shiftRight xb 32)) la lb)

/-- The block `s` (`q` digits) of `u`. -/
def blk (c : Cfg) (u s : Nat) : Nat :=
  Nat.mod (Nat.shiftRight u (Nat.mul (Nat.mul 64 c.q) s)) (Nat.pow 2 (Nat.mul 64 c.q))

/-- The digit `p` of `u` in base `X`. -/
def dg (u p : Nat) : Nat := Nat.mod (Nat.shiftRight u (Nat.mul 64 p)) X

/-- `∑_{p ∈ ps} dg u p`. -/
def sumD (u : Nat) (ps : List Nat) : Nat := lsum (dg u) ps

/-- `|P - Q|` in truncated subtraction. -/
def absD (P Q : Nat) : Nat := Nat.add (Nat.sub P Q) (Nat.sub Q P)

/-- The positive part of the coordinate `m` of an entry of `R`. -/
def eP (c : Cfg) (W1 W2 Bp m : Nat) : Nat :=
  Nat.add (dg Bp m) (Nat.add (sumD W2 (nthL c.pos m)) (sumD W1 (nthL c.neg m)))

/-- The negative part of the coordinate `m` of an entry of `R`. -/
def eQ (c : Cfg) (W1 W2 Bn m : Nat) : Nat :=
  Nat.add (dg Bn m) (Nat.add (sumD W1 (nthL c.pos m)) (sumD W2 (nthL c.neg m)))

/-- `∑_m |Rᵐ|` of one entry. -/
def eSum (c : Cfg) (W1 W2 Bp Bn : Nat) : Nat :=
  natSum (fun m => absD (eP c W1 W2 Bp m) (eQ c W1 W2 Bn m)) c.n

/-- `∑_{s<K} ∑_m |Rᵐ|` of a row of a tile. -/
def rSum (c : Cfg) (K acc accZ Bp Bn zz iz : Nat) : Nat :=
  natSum (fun s => eSum c (Nat.add (blk c acc s) zz) (Nat.add iz (blk c accZ s)) (blk c Bp s) (blk c Bn s)) K

/-- The packed `s² B` part (sign given by the mask `pm`) of one cell `j + 1024 e + 16384 w` in the column
group `b0 ≤ j < b0 + K`. -/
def cellV (c : Cfg) (pm b0 K code : Nat) : Nat :=
  cond (Nat.ble b0 (Nat.mod code 1024) && Nat.blt (Nat.mod code 1024) (Nat.add b0 K))
    (natSum (fun m => cond (Nat.testBit pm (Nat.add (Nat.mul c.n (Nat.mod (Nat.div code 1024) 16)) m))
        (Nat.shiftLeft (Nat.mul (Nat.mul 3 (Nat.div code 16384)) c.s2)
          (Nat.mul 64 (Nat.add (Nat.mul (Nat.sub (Nat.mod code 1024) b0) c.q) m))) 0) c.n) 0

/-- The packed `s² B` part of a row. -/
def bPk (c : Cfg) (pm b0 K : Nat) (cl : List Nat) : Nat := lsum (cellV c pm b0 K) cl

/-- `R⁰ᵢᵢ ≥ Dl` at the diagonal entry (block `k`). -/
def diagOK (c : Cfg) (k acc accZ Bp Bn zz iz Dl : Nat) : Bool :=
  Nat.ble (Nat.add (eQ c (Nat.add (blk c acc k) zz) (Nat.add iz (blk c accZ k)) (blk c Bn k) 0) Dl)
    (eP c (Nat.add (blk c acc k) zz) (Nat.add iz (blk c accZ k)) (blk c Bp k) 0)

/-- The check of the row `k` of a tile. -/
def rowOK (c : Cfg) (a0 b0 K k : Nat) (la lb cl : List Nat) (U Dl accZ zz : Nat) : Bool :=
  let acc := rowAcc c K k la lb
  let iz := blk c acc K
  let dgl := Nat.beq a0 b0
  let Bp := Nat.add (bPk c c.pp b0 K cl)
    (cond dgl (Nat.shiftLeft (Nat.mul (Nat.mul 2 (dOf (Nat.add a0 k))) c.s2) (Nat.mul (Nat.mul 64 c.q) k)) 0)
  let Bn := bPk c c.pn b0 K cl
  Nat.ble (rSum c K acc accZ Bp Bn zz iz) U && (!dgl || diagOK c k acc accZ Bp Bn zz iz Dl)

/-- The check of the tile: rows `a0, …, a1 - 1` (data `la`, cells `cellsA`) against the columns
`b0, …, b1 - 1` (data `lb`), with the bounds `U` and `Dl`. -/
def tileOK (c : Cfg) (a0 a1 b0 b1 : Nat) (la lb : List Nat) (cellsA : List (List Nat)) (U Dl : List Nat) :
    Bool :=
  let K := Nat.sub b1 b0
  let accZ := zAcc c K la lb
  let zz := blk c accZ K
  natAll (fun k => rowOK c a0 b0 K k la lb (nthL cellsA k) (nthN U k) (nthN Dl k) accZ zz) (Nat.sub a1 a0)

/-- The row bounds of a group: `∑_b U_b[k] ≤ 2 Dl[k]` for every row `k`. -/
def boundOK (Uf : Nat → List Nat) (Dl : List Nat) : Bool :=
  natAll (fun k => Nat.ble (natSum (fun b => nthN (Uf b) k) 12) (Nat.mul 2 (nthN Dl k))) 57

/-! ## The six block certificates -/

/-- `ξ = 1`. -/
def C1 : Cfg := ⟨1, 1, 262144, 4095, 0, [[0]], [[]]⟩
/-- `ξ = -1`. -/
def C2 : Cfg := ⟨1, 1, 262144, 1365, 2730, [[0]], [[]]⟩
/-- `ξ² = -1 - ξ`. -/
def C3 : Cfg := ⟨2, 3, 262144, 2396745, 12782640, [[1], [2]], [[0], [0]]⟩
/-- `ξ² = -1`. -/
def C4 : Cfg := ⟨2, 3, 262144, 592137, 9474192, [[1], [2]], [[], [0]]⟩
/-- `ξ² = -1 + ξ`. -/
def C6 : Cfg := ⟨2, 3, 262144, 4363305, 10816080, [[0, 1], [2]], [[], [0]]⟩
/-- `ξ⁴ = -1 + ξ²`. -/
def C12 : Cfg := ⟨4, 7, 262144, 36283892401185, 145703026360320, [[1, 3], [2, 4], [5], [6]], [[], [], [1], [0, 2]]⟩

/-- The first row of the group `a`. -/
def g0 (a : Nat) : Nat := 57 * a
/-- One past the last row of the group `a`. -/
def g1 (a : Nat) : Nat := min (57 * a + 57) 683

end F271
