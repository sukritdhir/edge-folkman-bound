import Folkman271.Packing

/-!
# What the tile check computes

For one row `k` of a tile, `rowOK` computes, for every column `s` of the tile and every coordinate `m`,
two natural numbers `eP` and `eQ` with
`eP - eQ = s² · Bloc s m - ∑_{p < q} pwsh p m · Sloc s p`,
where `Bloc` is the coordinate `m` of the block entry (from the cell list of the row) and `Sloc s p` the
correlation of the factor rows (digit `p` of `∑ₜ (∑ᵣ L X^r)(∑ᵣ' L' X^(n-1-r'))`).  It checks
`∑ₛ ∑ₘ |eP - eQ| ≤ U` and, on the diagonal, `eP - eQ ≥ Dl` at `(k, 0)`.
-/

open Finset

namespace F271

/-! ## The operations of the check in standard notation -/

theorem f24_eq (y k : Nat) : f24 y k = y / 2 ^ (24 * k) % 2 ^ 24 := by
  unfold f24; rw [Nat.mul_eq, shr_eq]; rfl

theorem f24_lt (y k : Nat) : f24 y k < 2 ^ 24 := by rw [f24_eq]; exact Nat.mod_lt _ (by decide)

theorem f24_div (y a r : Nat) : f24 (y / 2 ^ (24 * a)) r = f24 y (a + r) := by
  rw [f24_eq, f24_eq, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add]

theorem mulB_eq (c : Cfg) (y : Nat) : mulB c y = ∑ r ∈ range c.n, f24 y r * X ^ r := by
  unfold mulB; rw [natSum_eq]; rfl

theorem colB_eq (c : Cfg) (y : Nat) : colB c y = ∑ r ∈ range c.n, f24 y r * X ^ (c.n - 1 - r) := by
  unfold colB; rw [natSum_eq]; rfl

theorem offB_eq (c : Cfg) : offB c = ∑ r ∈ range c.n, OFF * X ^ r := by
  unfold offB; rw [natSum_eq]; rfl

theorem offB_rev (c : Cfg) : offB c = ∑ r ∈ range c.n, OFF * X ^ (c.n - 1 - r) := by
  rw [offB_eq, sum_reflect (fun r => OFF * X ^ r)]

theorem OFF_lt : OFF < 2 ^ 24 := by decide

/-! ## The packed columns -/

/-- The fields of the column `s` of a packed column number (the zero column `OFF` for `s = K`). -/
def colE (c : Cfg) (K y s r : Nat) : Nat := if s < K then f24 (y / 2 ^ (24 * c.n * s)) r else OFF

theorem colE_lt (c : Cfg) (K y s r : Nat) : colE c K y s r < 2 ^ 24 := by
  unfold colE; split_ifs
  · exact f24_lt _ _
  · exact OFF_lt

theorem pieceC_eq (c : Cfg) (K y : Nat) :
    pieceC c K y = ∑ s ∈ range (K + 1),
      (∑ r ∈ range c.n, colE c K y s r * X ^ (c.n - 1 - r)) * X ^ (c.q * s) := by
  unfold pieceC
  rw [natSum_eq, Finset.sum_range_succ]
  simp only [Nat.add_eq, Nat.mul_eq, shl_eq, shr_eq, mul_assoc 64, two_pow_64]
  congr 1
  · apply Finset.sum_congr rfl; intro s hs
    have hs := Finset.mem_range.1 hs
    rw [colB_eq]
    congr 1
    apply Finset.sum_congr rfl; intro r _
    unfold colE; rw [ite_eq_left hs]
  · rw [offB_rev]
    congr 1
    apply Finset.sum_congr rfl; intro r _
    unfold colE; rw [ite_eq_right (Nat.lt_irrefl K)]

theorem mul_pieceC (c : Cfg) (hq : c.q = 2 * c.n - 1) (a : Nat → Nat) (K y : Nat) :
    (∑ r ∈ range c.n, a r * X ^ r) * pieceC c K y =
      ∑ s ∈ range (K + 1), ∑ p ∈ range c.q, corr c.n a (colE c K y s) p * X ^ (c.q * s + p) := by
  rw [pieceC_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [← mul_assoc, mul_colB, Finset.sum_mul, ← hq]
  apply Finset.sum_congr rfl; intro p _
  rw [pow_add]; ring

/-! ## The packed products of a tile row -/

/-- The fields of the row `k` of the item `t` of a group. -/
def rowF (c : Cfg) (k : Nat) (la : List Nat) (t r : Nat) : Nat := f24 (la.getD t 0 / 2 ^ (32 + 24 * c.n * k)) r

/-- The packed column number of the item `t`. -/
def colY (lb : List Nat) (t : Nat) : Nat := lb.getD t 0 / 2 ^ 32

/-- The digits of `rowAcc`: block `s`, digit `p`. -/
def accD (c : Cfg) (K k : Nat) (la lb : List Nat) (s p : Nat) : Nat :=
  ∑ t ∈ range (min la.length lb.length), corr c.n (rowF c k la t) (colE c K (colY lb t) s) p

/-- The digits of `zAcc`: block `s`, digit `p`. -/
def accZD (c : Cfg) (K : Nat) (la lb : List Nat) (s p : Nat) : Nat :=
  ∑ t ∈ range (min la.length lb.length), corr c.n (fun _ => OFF) (colE c K (colY lb t) s) p

theorem sum_swap3 (T S Q : Nat) (f : Nat → Nat → Nat → Nat) :
    ∑ t ∈ range T, ∑ s ∈ range S, ∑ p ∈ range Q, f t s p = ∑ s ∈ range S, ∑ p ∈ range Q, ∑ t ∈ range T, f t s p := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.sum_comm]

theorem rowAcc_eq (c : Cfg) (hq : c.q = 2 * c.n - 1) (K k : Nat) (la lb : List Nat) :
    rowAcc c K k la lb = ∑ s ∈ range (K + 1), ∑ p ∈ range c.q, accD c K k la lb s p * X ^ (c.q * s + p) := by
  unfold rowAcc
  rw [zipSum_eq]
  have e : ∀ t ∈ range (min la.length lb.length),
      Nat.mul (mulB c (Nat.shiftRight (la.getD t 0) (Nat.add 32 (Nat.mul (Nat.mul 24 c.n) k))))
        (pieceC c K (Nat.shiftRight (lb.getD t 0) 32)) =
      ∑ s ∈ range (K + 1), ∑ p ∈ range c.q,
        corr c.n (rowF c k la t) (colE c K (colY lb t) s) p * X ^ (c.q * s + p) := by
    intro t _
    rw [Nat.mul_eq, mulB_eq, mul_pieceC c hq]
    simp only [Nat.add_eq, Nat.mul_eq, shr_eq]
    rfl
  rw [Finset.sum_congr rfl e, sum_swap3]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro p _
  unfold accD
  rw [Finset.sum_mul]

theorem zAcc_eq (c : Cfg) (hq : c.q = 2 * c.n - 1) (K : Nat) (la lb : List Nat) :
    zAcc c K la lb = ∑ s ∈ range (K + 1), ∑ p ∈ range c.q, accZD c K la lb s p * X ^ (c.q * s + p) := by
  unfold zAcc
  rw [zipSum_eq, Nat.mul_eq, Finset.mul_sum]
  have e : ∀ t ∈ range (min la.length lb.length),
      offB c * pieceC c K (Nat.shiftRight (lb.getD t 0) 32) =
      ∑ s ∈ range (K + 1), ∑ p ∈ range c.q,
        corr c.n (fun _ => OFF) (colE c K (colY lb t) s) p * X ^ (c.q * s + p) := by
    intro t _
    rw [offB_eq, mul_pieceC c hq]
    simp only [shr_eq]
    rfl
  rw [Finset.sum_congr rfl e, sum_swap3]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro p _
  unfold accZD
  rw [Finset.sum_mul]

/-! ## Bounds on the digits -/

theorem corr_lt (c : Cfg) (hn : c.n ≤ 4) (a b : Nat → Nat) (ha : ∀ r, a r < 2 ^ 24) (hb : ∀ r, b r < 2 ^ 24)
    (p : Nat) : corr c.n a b p ≤ 16 * (2 ^ 48) := by
  have h := corr_le c.n a b (2 ^ 24) (fun r => (ha r).le) (fun r => (hb r).le) p
  have h2 : c.n * c.n ≤ 16 := Nat.mul_le_mul hn hn |>.trans (by norm_num)
  calc corr c.n a b p ≤ c.n * c.n * (2 ^ 24 * 2 ^ 24) := h
    _ ≤ 16 * (2 ^ 24 * 2 ^ 24) := Nat.mul_le_mul_right _ h2
    _ = 16 * 2 ^ 48 := by norm_num

theorem accD_le (c : Cfg) (hn : c.n ≤ 4) (K k : Nat) (la lb : List Nat) (hT : min la.length lb.length ≤ 1023)
    (s p : Nat) : accD c K k la lb s p ≤ 1023 * (16 * 2 ^ 48) := by
  unfold accD
  calc _ ≤ ∑ _t ∈ range (min la.length lb.length), 16 * 2 ^ 48 := by
        apply Finset.sum_le_sum; intro t _
        exact corr_lt c hn _ _ (fun r => f24_lt _ _) (fun r => colE_lt _ _ _ _ _) p
    _ = min la.length lb.length * (16 * 2 ^ 48) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
    _ ≤ 1023 * (16 * 2 ^ 48) := Nat.mul_le_mul_right _ hT

theorem accZD_le (c : Cfg) (hn : c.n ≤ 4) (K : Nat) (la lb : List Nat) (hT : min la.length lb.length ≤ 1023)
    (s p : Nat) : accZD c K la lb s p ≤ 1023 * (16 * 2 ^ 48) := by
  unfold accZD
  calc _ ≤ ∑ _t ∈ range (min la.length lb.length), 16 * 2 ^ 48 := by
        apply Finset.sum_le_sum; intro t _
        exact corr_lt c hn _ _ (fun r => OFF_lt) (fun r => colE_lt _ _ _ _ _) p
    _ = min la.length lb.length * (16 * 2 ^ 48) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
    _ ≤ 1023 * (16 * 2 ^ 48) := Nat.mul_le_mul_right _ hT

/-! ## The coordinates of the powers of the root and the configurations -/

/-- The coordinate `m` of `ξ^e` (`ξ` the root of the block), read off the masks of the configuration. -/
def pwz (c : Cfg) (e m : Nat) : Int :=
  (if Nat.testBit c.pp (c.n * e + m) then 1 else 0) - (if Nat.testBit c.pn (c.n * e + m) then 1 else 0)

/-- The coordinate `m` of `ξ^(p - (n - 1))`, the power that goes with the digit `p` of a correlation. -/
def pwsh (c : Cfg) (p m : Nat) : Int := pwz c ((p + 13 - c.n) % 12) m

/-- The properties of a configuration that the proof uses (checked by `decide`). -/
structure CfgOK (c : Cfg) : Prop where
  n_pos : 0 < c.n
  n_le : c.n ≤ 4
  q_eq : c.q = 2 * c.n - 1
  s2_le : c.s2 ≤ 2 ^ 18
  pos_lt : ∀ m < c.n, ∀ x ∈ nthL c.pos m, x < c.q
  neg_lt : ∀ m < c.n, ∀ x ∈ nthL c.neg m, x < c.q
  count_eq : ∀ m < c.n, ∀ p < c.q, ((nthL c.pos m).count p : Int) - (nthL c.neg m).count p = pwsh c p m

theorem cfgOK_C1 : CfgOK C1 := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem cfgOK_C2 : CfgOK C2 := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem cfgOK_C3 : CfgOK C3 := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem cfgOK_C4 : CfgOK C4 := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem cfgOK_C6 : CfgOK C6 := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem cfgOK_C12 : CfgOK C12 := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem lsum_finset_comm {α M : Type*} [AddCommMonoid M] (l : List α) (s : Finset Nat) (f : α → Nat → M) :
    (l.map fun a => ∑ b ∈ s, f a b).sum = ∑ b ∈ s, (l.map fun a => f a b).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem list_count_sum (l : List Nat) (q : Nat) (hl : ∀ x ∈ l, x < q) (f : Nat → Int) :
    (l.map f).sum = ∑ p ∈ range q, (l.count p : Int) * f p := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
    have hx : x < q := hl x List.mem_cons_self
    simp only [List.count_cons, beq_iff_eq]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_range.2 hx) h

theorem CfgOK.posneg {c : Cfg} (hc : CfgOK c) {m : Nat} (hm : m < c.n) (f : Nat → Int) :
    ((nthL c.pos m).map f).sum - ((nthL c.neg m).map f).sum = ∑ p ∈ range c.q, pwsh c p m * f p := by
  rw [list_count_sum _ c.q (hc.pos_lt m hm), list_count_sum _ c.q (hc.neg_lt m hm), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro p hp
  rw [← hc.count_eq m hm p (Finset.mem_range.1 hp)]; ring

/-! ## The packed block entries -/

/-- `1` if the bit is set. -/
def bitN (pm idx : Nat) : Nat := if Nat.testBit pm idx then 1 else 0

/-- The digit `p` of the block `s` of `cellV c pm b0 K code`. -/
def cellDig (c : Cfg) (pm b0 code s p : Nat) : Nat :=
  if code % 1024 = b0 + s ∧ p < c.n then bitN pm (c.n * (code / 1024 % 16) + p) * (3 * (code / 16384) * c.s2)
  else 0

theorem nmod (a b : Nat) : Nat.mod a b = a % b := rfl
theorem ndiv (a b : Nat) : Nat.div a b = a / b := rfl

theorem cellV_eq (c : Cfg) (hnq : c.n ≤ c.q) (pm b0 K code : Nat) :
    cellV c pm b0 K code = ∑ s ∈ range K, ∑ p ∈ range c.q, cellDig c pm b0 code s p * X ^ (c.q * s + p) := by
  unfold cellV
  simp only [nmod, ndiv, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, shl_eq]
  by_cases h : b0 ≤ code % 1024 ∧ code % 1024 < b0 + K
  · have hb : (Nat.ble b0 (code % 1024) && Nat.blt (code % 1024) (b0 + K)) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact h
    rw [hb, Bool.cond_true, natSum_eq]
    symm
    rw [Finset.sum_eq_single (code % 1024 - b0)]
    · rw [← Finset.sum_subset (Finset.range_subset_range.2 hnq)]
      · apply Finset.sum_congr rfl; intro m hm
        have hm := Finset.mem_range.1 hm
        unfold cellDig bitN
        rw [ite_eq_left ⟨by omega, hm⟩]
        rw [show 64 * ((code % 1024 - b0) * c.q + m) = 64 * (c.q * (code % 1024 - b0) + m) by ring, two_pow_64]
        cases Nat.testBit pm (c.n * (code / 1024 % 16) + m) <;> simp
      · intro p _ hp
        unfold cellDig
        rw [ite_eq_right (fun h' => hp (Finset.mem_range.2 h'.2)), zero_mul]
    · intro s _ hs
      apply Finset.sum_eq_zero; intro p _
      unfold cellDig
      rw [ite_eq_right (fun h' => hs (by omega)), zero_mul]
    · intro h'; exfalso; exact h' (Finset.mem_range.2 (by omega))
  · have hb : (Nat.ble b0 (code % 1024) && Nat.blt (code % 1024) (b0 + K)) = false := by
      rw [Bool.eq_false_iff]; intro h'; rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h'; exact h h'
    rw [hb, Bool.cond_false]
    symm
    apply Finset.sum_eq_zero; intro s hs
    apply Finset.sum_eq_zero; intro p _
    unfold cellDig
    rw [ite_eq_right (fun h' => h ⟨by omega, by have := Finset.mem_range.1 hs; omega⟩), zero_mul]

/-- The digits of the packed block entries of a row (with the diagonal term `dd` at block `k`). -/
def bD (c : Cfg) (pm b0 : Nat) (cl : List Nat) (dg0 : Bool) (k dd s p : Nat) : Nat :=
  (cl.map fun code => cellDig c pm b0 code s p).sum + (if dg0 = true ∧ s = k ∧ p = 0 then dd else 0)

theorem bPk_eq (c : Cfg) (hnq : c.n ≤ c.q) (hq : 0 < c.q) (pm b0 K : Nat) (cl : List Nat) (dg0 : Bool) (k dd : Nat)
    (hk : dg0 = true → k < K) :
    Nat.add (bPk c pm b0 K cl) (cond dg0 (Nat.shiftLeft dd (Nat.mul (Nat.mul 64 c.q) k)) 0) =
      ∑ s ∈ range K, ∑ p ∈ range c.q, bD c pm b0 cl dg0 k dd s p * X ^ (c.q * s + p) := by
  unfold bPk bD
  have hV : cellV c pm b0 K = fun code =>
      ∑ s ∈ range K, ∑ p ∈ range c.q, cellDig c pm b0 code s p * X ^ (c.q * s + p) :=
    funext (cellV_eq c hnq pm b0 K)
  rw [lsum_eq, Nat.add_eq, hV]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [lsum_finset_comm]
  congr 1
  · apply Finset.sum_congr rfl; intro s _
    rw [lsum_finset_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [← List.sum_map_mul_right]
  · cases dg0 with
    | false => simp
    | true =>
      have hk := hk rfl
      rw [Bool.cond_true, Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single 0]
        · simp only [true_and, ite_true, add_zero, shl_eq, Nat.mul_eq, mul_assoc, two_pow_64]
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_range.2 hq) h
      · intro s _ hs; apply Finset.sum_eq_zero; intro p _; simp [hs]
      · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem bPk_eq' (c : Cfg) (hnq : c.n ≤ c.q) (hq : 0 < c.q) (pm b0 K : Nat) (cl : List Nat) :
    bPk c pm b0 K cl = ∑ s ∈ range K, ∑ p ∈ range c.q, bD c pm b0 cl false 0 0 s p * X ^ (c.q * s + p) := by
  rw [← bPk_eq c hnq hq pm b0 K cl false 0 0 (fun h => absurd h Bool.false_ne_true)]
  simp

theorem bD_le (c : Cfg) (pm b0 : Nat) (cl : List Nat) (dg0 : Bool) (k dd s p : Nat) :
    bD c pm b0 cl dg0 k dd s p ≤ (cl.map fun code => 3 * (code / 16384) * c.s2).sum + dd := by
  unfold bD
  apply Nat.add_le_add
  · apply List.sum_le_sum; intro code _
    unfold cellDig bitN
    split_ifs <;> simp
  · split_ifs <;> simp

/-! ## The row check -/

theorem tsub_abs (P Q : Nat) : (((P - Q) + (Q - P) : Nat) : Int) = |(P : Int) - Q| := by
  rcases le_total P Q with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-- The correlation of two integer digit sequences. -/
def corrZ (n : Nat) (a b : Nat → Int) (p : Nat) : Int :=
  ∑ r ∈ range n, ∑ r' ∈ range n, if r + (n - 1) = p + r' then a r * b r' else 0

theorem corr_combine (n : Nat) (a b : Nat → Nat) (O p : Nat) :
    (corr n a b p : Int) + corr n (fun _ => O) (fun _ => O) p - corr n a (fun _ => O) p -
        corr n (fun _ => O) b p =
      corrZ n (fun r => (a r : Int) - O) (fun r => (b r : Int) - O) p := by
  unfold corr corrZ
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro r _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro r' _
  split_ifs <;> ring

theorem list_sum_sub (l : List Nat) (f g : Nat → Int) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem cast_lsum (u : Nat) (l : List Nat) : ((lsum (dg u) l : Nat) : Int) = (l.map fun p => (dg u p : Int)).sum := by
  rw [lsum_eq, Nat.cast_list_sum, List.map_map]; rfl

/-- The coordinate `m` of the block entry `(a0 + k, b0 + s)` from the cell list `cl` of the row. -/
def Bloc (c : Cfg) (a0 b0 k : Nat) (cl : List Nat) (s m : Nat) : Int :=
  (cl.map fun code => if code % 1024 = b0 + s then
      3 * ((code / 16384 : Nat) : Int) * pwz c (code / 1024 % 16) m else 0).sum +
    (if a0 = b0 ∧ s = k ∧ m = 0 then 2 * (dOf (a0 + k) : Int) else 0)

/-- The digit `p` of the correlation of the factor rows `a0 + k` and `b0 + s`. -/
def Sloc (c : Cfg) (K k : Nat) (la lb : List Nat) (s p : Nat) : Int :=
  ∑ t ∈ range (min la.length lb.length),
    corrZ c.n (fun r => (rowF c k la t r : Int) - OFF) (fun r => (colE c K (colY lb t) s r : Int) - OFF) p

/-- The coordinate `m` of the entry `(a0 + k, b0 + s)` of `s² B - L L*`. -/
def Rloc (c : Cfg) (a0 b0 K k : Nat) (la lb cl : List Nat) (s m : Nat) : Int :=
  (c.s2 : Int) * Bloc c a0 b0 k cl s m - ∑ p ∈ range c.q, pwsh c p m * Sloc c K k la lb s p

theorem colE_top (c : Cfg) (K y : Nat) : colE c K y K = fun _ => OFF := by
  funext r; unfold colE; rw [ite_eq_right (Nat.lt_irrefl K)]

theorem bound_small : 1023 * (16 * 2 ^ 48) + 1023 * (16 * 2 ^ 48) < X := by rw [X_eq]; norm_num

/-- The digits of the two correlation sums of the check. -/
theorem fW_eq (c : Cfg) (hc : CfgOK c) (K k : Nat) (la lb : List Nat) (hT : min la.length lb.length ≤ 1023)
    {s p : Nat} (hs : s < K) (hp : p < c.q) :
    (dg (Nat.add (blk c (rowAcc c K k la lb) s) (blk c (zAcc c K la lb) K)) p : Int) -
        dg (Nat.add (blk c (rowAcc c K k la lb) K) (blk c (zAcc c K la lb) s)) p = Sloc c K k la lb s p := by
  have hq0 : 0 < c.q := by have := hc.n_pos; have := hc.q_eq; omega
  have hA : ∀ s' < K + 1, ∀ p' < c.q, dg (rowAcc c K k la lb) (c.q * s' + p') = accD c K k la lb s' p' := by
    intro s' hs' p' hp'
    rw [rowAcc_eq c hc.q_eq]
    exact dg_double _ _ _ hq0 (fun s _ p _ => lt_of_le_of_lt (accD_le c hc.n_le K k la lb hT s p)
      (lt_of_le_of_lt (Nat.le_add_right _ _) bound_small)) hs' hp'
  have hZ : ∀ s' < K + 1, ∀ p' < c.q, dg (zAcc c K la lb) (c.q * s' + p') = accZD c K la lb s' p' := by
    intro s' hs' p' hp'
    rw [zAcc_eq c hc.q_eq]
    exact dg_double _ _ _ hq0 (fun s _ p _ => lt_of_le_of_lt (accZD_le c hc.n_le K la lb hT s p)
      (lt_of_le_of_lt (Nat.le_add_right _ _) bound_small)) hs' hp'
  have hb : ∀ s1 < K + 1, ∀ s2 < K + 1, ∀ p' < c.q,
      dg (rowAcc c K k la lb) (c.q * s1 + p') + dg (zAcc c K la lb) (c.q * s2 + p') < X := by
    intro s1 hs1 s2 hs2 p' hp'
    rw [hA s1 hs1 p' hp', hZ s2 hs2 p' hp']
    exact lt_of_le_of_lt (Nat.add_le_add (accD_le c hc.n_le K k la lb hT _ _)
      (accZD_le c hc.n_le K la lb hT _ _)) bound_small
  rw [Nat.add_eq, Nat.add_eq, dg_blk_add c _ _ _ _ (fun p' hp' => hb s (by omega) K (by omega) p' hp') hp,
    dg_blk_add c _ _ _ _ (fun p' hp' => hb K (by omega) s (by omega) p' hp') hp,
    hA s (by omega) p hp, hA K (by omega) p hp, hZ s (by omega) p hp, hZ K (by omega) p hp]
  unfold accD accZD Sloc
  simp only [colE_top]
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro t _
  rw [← corr_combine]
  ring

theorem cellDig_sub (c : Cfg) (b0 code s m : Nat) (hm : m < c.n) :
    (cellDig c c.pp b0 code s m : Int) - cellDig c c.pn b0 code s m =
      c.s2 * (if code % 1024 = b0 + s then 3 * ((code / 16384 : Nat) : Int) * pwz c (code / 1024 % 16) m else 0) := by
  unfold cellDig bitN pwz
  by_cases h : code % 1024 = b0 + s
  · have hc : code % 1024 = b0 + s ∧ m < c.n := ⟨h, hm⟩
    rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left h]
    split_ifs <;> push_cast <;> ring
  · have hc : ¬(code % 1024 = b0 + s ∧ m < c.n) := fun h' => h h'.1
    rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right h]
    simp

/-- The coordinates of the packed block entries. -/
theorem dgB_sub (c : Cfg) (hc : CfgOK c) (a0 b0 K k : Nat) (cl : List Nat) (hk : a0 = b0 → k < K)
    (hBnd : (cl.map fun code => 3 * (code / 16384) * c.s2).sum + 2 * dOf (a0 + k) * c.s2 < X)
    {s m : Nat} (hs : s < K) (hm : m < c.n) :
    (dg (blk c (Nat.add (bPk c c.pp b0 K cl) (cond (Nat.beq a0 b0)
        (Nat.shiftLeft (Nat.mul (Nat.mul 2 (dOf (Nat.add a0 k))) c.s2) (Nat.mul (Nat.mul 64 c.q) k)) 0)) s) m : Int) -
      dg (blk c (bPk c c.pn b0 K cl) s) m = (c.s2 : Int) * Bloc c a0 b0 k cl s m := by
  have hq0 : 0 < c.q := by have := hc.n_pos; have := hc.q_eq; omega
  have hnq : c.n ≤ c.q := by have := hc.q_eq; omega
  have hmq : m < c.q := by omega
  have hk' : Nat.beq a0 b0 = true → k < K := fun h => hk (Nat.beq_eq ▸ h)
  rw [bPk_eq c hnq hq0 c.pp b0 K cl (Nat.beq a0 b0) k _ hk', bPk_eq' c hnq hq0 c.pn b0 K cl,
    dg_blk c _ s hmq, dg_blk c _ s hmq]
  have hlt : ∀ pm dg0 kk dd, dd ≤ 2 * dOf (a0 + k) * c.s2 →
      ∀ s' < K, ∀ p' < c.q, bD c pm b0 cl dg0 kk dd s' p' < X := by
    intro pm dg0 kk dd hdd s' _ p' _
    exact lt_of_le_of_lt (le_trans (bD_le c pm b0 cl dg0 kk dd s' p') (Nat.add_le_add_left hdd _)) hBnd
  rw [dg_double _ _ _ hq0 (hlt _ _ _ _ (by simp only [Nat.mul_eq, Nat.add_eq]; exact le_refl _)) hs hmq,
    dg_double _ _ _ hq0 (hlt _ _ _ _ (Nat.zero_le _)) hs hmq]
  unfold bD Bloc
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map]
  have e1 : (cl.map ((Nat.cast : Nat → Int) ∘ fun code => cellDig c c.pp b0 code s m)).sum -
      (cl.map ((Nat.cast : Nat → Int) ∘ fun code => cellDig c c.pn b0 code s m)).sum =
      c.s2 * (cl.map fun code => if code % 1024 = b0 + s then
        3 * ((code / 16384 : Nat) : Int) * pwz c (code / 1024 % 16) m else 0).sum := by
    rw [← list_sum_sub, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left; intro code _
    exact cellDig_sub c b0 code s m hm
  have e2 : ((if Nat.beq a0 b0 = true ∧ s = k ∧ m = 0 then
      Nat.mul (Nat.mul 2 (dOf (Nat.add a0 k))) c.s2 else 0 : Nat) : Int) =
      c.s2 * (if a0 = b0 ∧ s = k ∧ m = 0 then 2 * (dOf (a0 + k) : Int) else 0) := by
    simp only [Nat.beq_eq, Nat.mul_eq, Nat.add_eq]
    split_ifs <;> push_cast <;> ring
  have e3 : ((if false = true ∧ s = 0 ∧ m = 0 then 0 else 0 : Nat) : Int) = 0 := by simp
  rw [e3, add_zero, mul_add, ← e1, ← e2]
  ring

theorem eP_sub_eQ (c : Cfg) (hc : CfgOK c) (W1 W2 Bp Bn m : Nat) (hm : m < c.n) :
    (eP c W1 W2 Bp m : Int) - eQ c W1 W2 Bn m =
      ((dg Bp m : Int) - dg Bn m) - ∑ p ∈ range c.q, pwsh c p m * ((dg W1 p : Int) - dg W2 p) := by
  unfold eP eQ sumD
  simp only [Nat.add_eq, Nat.cast_add, cast_lsum]
  have h := hc.posneg hm (fun p => (dg W1 p : Int) - dg W2 p)
  rw [← h, list_sum_sub, list_sum_sub]
  ring

/-- The `K` entries of a row of a tile, coordinate by coordinate. -/
theorem entry_eq (c : Cfg) (hc : CfgOK c) (a0 b0 K k : Nat) (la lb cl : List Nat)
    (hT : min la.length lb.length ≤ 1023) (hk : a0 = b0 → k < K)
    (hBnd : (cl.map fun code => 3 * (code / 16384) * c.s2).sum + 2 * dOf (a0 + k) * c.s2 < X)
    {s m : Nat} (hs : s < K) (hm : m < c.n) :
    (eP c (Nat.add (blk c (rowAcc c K k la lb) s) (blk c (zAcc c K la lb) K))
        (Nat.add (blk c (rowAcc c K k la lb) K) (blk c (zAcc c K la lb) s))
        (blk c (Nat.add (bPk c c.pp b0 K cl) (cond (Nat.beq a0 b0)
          (Nat.shiftLeft (Nat.mul (Nat.mul 2 (dOf (Nat.add a0 k))) c.s2) (Nat.mul (Nat.mul 64 c.q) k)) 0)) s) m : Int) -
      eQ c (Nat.add (blk c (rowAcc c K k la lb) s) (blk c (zAcc c K la lb) K))
        (Nat.add (blk c (rowAcc c K k la lb) K) (blk c (zAcc c K la lb) s))
        (blk c (bPk c c.pn b0 K cl) s) m = Rloc c a0 b0 K k la lb cl s m := by
  rw [eP_sub_eQ c hc _ _ _ _ m hm, dgB_sub c hc a0 b0 K k cl hk hBnd hs hm]
  unfold Rloc
  congr 1
  apply Finset.sum_congr rfl; intro p hp
  rw [fW_eq c hc K k la lb hT hs (Finset.mem_range.1 hp)]

theorem cast_natSum (f : Nat → Nat) (n : Nat) : ((natSum f n : Nat) : Int) = ∑ k ∈ range n, (f k : Int) := by
  rw [natSum_eq, Nat.cast_sum]

/-- What the check of a row of a tile proves. -/
theorem rowOK_spec (c : Cfg) (hc : CfgOK c) (a0 b0 K k : Nat) (la lb cl : List Nat) (U Dl : Nat)
    (hT : min la.length lb.length ≤ 1023) (hk : a0 = b0 → k < K)
    (hBnd : (cl.map fun code => 3 * (code / 16384) * c.s2).sum + 2 * dOf (a0 + k) * c.s2 < X)
    (h : rowOK c a0 b0 K k la lb cl U Dl (zAcc c K la lb) (blk c (zAcc c K la lb) K) = true) :
    ∑ s ∈ range K, ∑ m ∈ range c.n, |Rloc c a0 b0 K k la lb cl s m| ≤ U ∧
      (a0 = b0 → (Dl : Int) ≤ Rloc c a0 b0 K k la lb cl k 0) := by
  unfold rowOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [Nat.ble_eq] at h1
    have h1' := (Nat.cast_le (α := Int)).2 h1
    unfold rSum at h1'
    rw [cast_natSum] at h1'
    refine le_trans (le_of_eq ?_) h1'
    apply Finset.sum_congr rfl; intro s hs
    unfold eSum
    rw [cast_natSum]
    apply Finset.sum_congr rfl; intro m hm
    unfold absD
    rw [Nat.add_eq, Nat.sub_eq, Nat.sub_eq, tsub_abs,
      entry_eq c hc a0 b0 K k la lb cl hT hk hBnd (Finset.mem_range.1 hs) (Finset.mem_range.1 hm)]
  · intro hab
    have hbeq : Nat.beq a0 b0 = true := by rw [Nat.beq_eq]; exact hab
    rcases h2 with h2 | h2
    · rw [hbeq] at h2; exact absurd h2 (by decide)
    · unfold diagOK at h2
      rw [Nat.ble_eq, Nat.add_eq] at h2
      have e := entry_eq c hc a0 b0 K k la lb cl hT hk hBnd (hk hab) hc.n_pos (m := 0)
      rw [← e]
      omega

end F271
