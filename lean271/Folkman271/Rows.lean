import Folkman271.TileSpec
import Folkman271.Checks.Tiles
import Folkman271.Checks.Misc

/-!
# Diagonal dominance of the coordinate matrices `R`

For each of the six block certificates `d`, the matrices `Rᵐ` (`m < n`) of the coordinates of
`R = s² B - L L*` (in the basis `1, ξ, …, ξ^(n-1)` of the root `ξ` of the block) satisfy
`∑ⱼ ∑ₘ |Rᵐ i j| ≤ 2 R⁰ i i` for every row `i` (`rows_dd`).  This collects the tile checks.
-/

open Finset

noncomputable section

namespace F271

/-- The cell list of the row `i`. -/
def cellRow (i : Nat) : List Nat := nthL (cellsOf (i / 57)) (i % 57)

/-- The field `r` of the row `i` in the item `t` of the factor data of the block certificate `d`. -/
def Dfield (d i t r : Nat) : Nat := f24 ((bdList d (i / 57)).getD t 0 / 2 ^ 32) ((cfg d).n * (i % 57) + r)

/-- The coordinate `r` of the entry `(i, t)` of the factor `L` of the block certificate `d`. -/
def Lg (d i t r : Nat) : Int := if t < (bdList d (i / 57)).length then (Dfield d i t r : Int) - OFF else 0

/-- The digit `p` of the correlation of the rows `i` and `j` of the factor. -/
def Sg (d p i j : Nat) : Int := ∑ t ∈ range 683, corrZ (cfg d).n (Lg d i t) (Lg d j t) p

/-- The coordinate `m` of the entry `(i, j)` of the block (without the factor `s²`). -/
def Bcg (d m i j : Nat) : Int :=
  ((cellRow i).map fun code => if code % 1024 = j then
      3 * ((code / 16384 : Nat) : Int) * pwz (cfg d) (code / 1024 % 16) m else 0).sum +
    (if i = j ∧ m = 0 then 2 * (dOf i : Int) else 0)

/-- The coordinate `m` of the entry `(i, j)` of `R = s² B - L L*`. -/
def Rg (d m i j : Nat) : Int :=
  ((cfg d).s2 : Int) * Bcg d m i j - ∑ p ∈ range (cfg d).q, pwsh (cfg d) p m * Sg d p i j

/-! ## The configurations -/

theorem cfgOK_of {d : Nat} (hd : d ∈ dList) : CfgOK (cfg d) := by
  simp only [dList, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cfgOK_C1
  · exact cfgOK_C2
  · exact cfgOK_C3
  · exact cfgOK_C4
  · exact cfgOK_C6
  · exact cfgOK_C12

theorem cfg_s2 {d : Nat} (hd : d ∈ dList) : (cfg d).s2 = 262144 := by
  simp only [dList, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem len_le {d : Nat} (hd : d ∈ dList) {a : Nat} (ha : a < 12) : (bdList d a).length ≤ 683 := by
  have h := lenCheck_eq
  unfold lenCheck at h
  rw [List.all_eq_true] at h
  have h2 := h d hd
  rw [List.all_eq_true] at h2
  have h3 := h2 a (List.mem_range.2 ha)
  rwa [Nat.ble_eq] at h3

theorem cell_bound {d : Nat} (hd : d ∈ dList) {i : Nat} (hi : i < 683) :
    ((cellRow i).map fun code => 3 * (code / 16384) * (cfg d).s2).sum + 2 * dOf i * (cfg d).s2 < X := by
  have h := List.all_eq_true.1 cellBoundCheck_eq i (List.mem_range.2 hi)
  rw [Nat.blt_eq, lsum_eq] at h
  rw [cfg_s2 hd]
  exact h

/-! ## From the tiles to the global matrices -/

theorem Bloc_eq (d : Nat) {a b k s : Nat} (hk : k < 57) (hs : s < 57) (m : Nat) :
    Bloc (cfg d) (57 * a) (57 * b) k (cellRow (57 * a + k)) s m = Bcg d m (57 * a + k) (57 * b + s) := by
  unfold Bloc Bcg
  congr 1
  have e : (57 * a = 57 * b ∧ s = k ∧ m = 0) ↔ (57 * a + k = 57 * b + s ∧ m = 0) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨by omega, by omega, h3⟩
  simp only [e]

theorem rowF_eq (d : Nat) {a k : Nat} (hk : k < 57) (t r : Nat) :
    rowF (cfg d) k (bdList d a) t r = Dfield d (57 * a + k) t r := by
  unfold rowF Dfield
  have e1 : (57 * a + k) / 57 = a := by omega
  have e2 : (57 * a + k) % 57 = k := by omega
  rw [e1, e2, ← f24_div, Nat.div_div_eq_div_mul, ← pow_add, mul_assoc]

theorem colE_eq (d : Nat) {b s K : Nat} (hs : s < 57) (hsK : s < K) (t r : Nat) :
    colE (cfg d) K (colY (bdList d b) t) s r = Dfield d (57 * b + s) t r := by
  unfold colE colY Dfield
  have e1 : (57 * b + s) / 57 = b := by omega
  have e2 : (57 * b + s) % 57 = s := by omega
  rw [ite_eq_left hsK, e1, e2, ← f24_div, mul_assoc]

theorem corrZ_zero_left (n : Nat) (b : Nat → Int) (p : Nat) : corrZ n (fun _ => 0) b p = 0 := by
  unfold corrZ; simp

theorem corrZ_zero_right (n : Nat) (a : Nat → Int) (p : Nat) : corrZ n a (fun _ => 0) p = 0 := by
  unfold corrZ; simp

theorem Sloc_eq {d : Nat} (hd : d ∈ dList) {a b k s K : Nat} (ha : a < 12) (hk : k < 57)
    (hs : s < 57) (hsK : s < K) (p : Nat) :
    Sloc (cfg d) K k (bdList d a) (bdList d b) s p = Sg d p (57 * a + k) (57 * b + s) := by
  unfold Sloc Sg
  have e1 : (57 * a + k) / 57 = a := by omega
  have e2 : (57 * b + s) / 57 = b := by omega
  have hT : min (bdList d a).length (bdList d b).length ≤ 683 :=
    le_trans (min_le_left _ _) (len_le hd ha)
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hT)]
  · apply Finset.sum_congr rfl; intro t ht
    have ht := Finset.mem_range.1 ht
    have hLa : Lg d (57 * a + k) t = fun r => (Dfield d (57 * a + k) t r : Int) - OFF := by
      funext r; unfold Lg; rw [e1, ite_eq_left (lt_of_lt_of_le ht (min_le_left _ _))]
    have hLb : Lg d (57 * b + s) t = fun r => (Dfield d (57 * b + s) t r : Int) - OFF := by
      funext r; unfold Lg; rw [e2, ite_eq_left (lt_of_lt_of_le ht (min_le_right _ _))]
    rw [hLa, hLb]
    simp only [rowF_eq d hk, colE_eq d hs hsK]
  · intro t _ ht
    have ht : ¬t < min (bdList d a).length (bdList d b).length := fun h => ht (Finset.mem_range.2 h)
    rcases Nat.lt_or_ge t (bdList d a).length with h | h
    · have h' : ¬t < (bdList d b).length := fun h' => ht (lt_min h h')
      have hLb : Lg d (57 * b + s) t = fun _ => 0 := by
        funext r; unfold Lg; rw [e2, ite_eq_right h']
      rw [hLb, corrZ_zero_right]
    · have hLa : Lg d (57 * a + k) t = fun _ => 0 := by
        funext r; unfold Lg; rw [e1, ite_eq_right (Nat.not_lt.2 h)]
      rw [hLa, corrZ_zero_left]

theorem Rloc_eq {d : Nat} (hd : d ∈ dList) {a b k s K : Nat} (ha : a < 12) (hk : k < 57)
    (hs : s < 57) (hsK : s < K) (m : Nat) :
    Rloc (cfg d) (57 * a) (57 * b) K k (bdList d a) (bdList d b) (cellRow (57 * a + k)) s m =
      Rg d m (57 * a + k) (57 * b + s) := by
  unfold Rloc Rg
  rw [Bloc_eq d hk hs]
  have e : ∑ p ∈ range (cfg d).q, pwsh (cfg d) p m * Sloc (cfg d) K k (bdList d a) (bdList d b) s p =
      ∑ p ∈ range (cfg d).q, pwsh (cfg d) p m * Sg d p (57 * a + k) (57 * b + s) :=
    Finset.sum_congr rfl (fun p _ => by rw [Sloc_eq hd ha hk hs hsK])
  rw [e]

theorem tileOK_row {c : Cfg} {a0 a1 b0 b1 : Nat} {la lb : List Nat} {cellsA : List (List Nat)} {U Dl : List Nat}
    (h : tileOK c a0 a1 b0 b1 la lb cellsA U Dl = true) {k : Nat} (hk : k < a1 - a0) :
    rowOK c a0 b0 (b1 - b0) k la lb (nthL cellsA k) (nthN U k) (nthN Dl k) (zAcc c (b1 - b0) la lb)
      (blk c (zAcc c (b1 - b0) la lb) (b1 - b0)) = true := by
  unfold tileOK at h
  exact (natAll_eq _ _).1 h k hk

theorem g_len {b : Nat} (hb : b < 12) : g1 b - 57 * b = if b < 11 then 57 else 56 := by
  unfold g1; split_ifs <;> omega

/-- The rows `0, …, 682` are the groups `57 b + s`. -/
theorem sum_groups (f : Nat → Int) :
    ∑ j ∈ range 683, f j = ∑ b ∈ range 12, ∑ s ∈ range (g1 b - 57 * b), f (57 * b + s) := by
  have h1 : ∀ B : Nat, ∑ j ∈ range (57 * B), f j = ∑ b ∈ range B, ∑ s ∈ range 57, f (57 * b + s) := by
    intro B
    induction B with
    | zero => simp
    | succ B ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      exact (Finset.sum_range_succ (fun b => ∑ s ∈ range 57, f (57 * b + s)) B).symm
  rw [show (683 : Nat) = 57 * 11 + 56 by norm_num, Finset.sum_range_add, h1,
    Finset.sum_range_succ (fun b => ∑ s ∈ range (g1 b - 57 * b), f (57 * b + s)) 11]
  have e1 : ∑ b ∈ range 11, ∑ s ∈ range 57, f (57 * b + s) =
      ∑ b ∈ range 11, ∑ s ∈ range (g1 b - 57 * b), f (57 * b + s) := by
    apply Finset.sum_congr rfl; intro b hb
    have hb := Finset.mem_range.1 hb
    rw [g_len (by omega), ite_eq_left hb]
  have e2 : g1 11 - 57 * 11 = 56 := by unfold g1; norm_num
  rw [e1, e2]

/-- Diagonal dominance of the rows of the coordinate matrices. -/
theorem rows_dd {d : Nat} (hd : d ∈ dList) {i : Nat} (hi : i < 683) :
    ∑ j ∈ range 683, ∑ m ∈ range (cfg d).n, |Rg d m i j| ≤ 2 * Rg d 0 i i := by
  have hc := cfgOK_of hd
  obtain ⟨a, k, ha, hk, rfl⟩ : ∃ a k, a < 12 ∧ k < 57 ∧ i = 57 * a + k :=
    ⟨i / 57, i % 57, by omega, by omega, by omega⟩
  have hka : k < g1 a - 57 * a := by unfold g1; omega
  have htile : ∀ b < 12,
      ∑ s ∈ range (g1 b - 57 * b), ∑ m ∈ range (cfg d).n, |Rg d m (57 * a + k) (57 * b + s)| ≤
        nthN (Ulist d a b) k ∧
      (b = a → (nthN (Dllist d a) k : Int) ≤ Rg d 0 (57 * a + k) (57 * a + k)) := by
    intro b hb
    have hrow : rowOK (cfg d) (57 * a) (57 * b) (g1 b - 57 * b) k (bdList d a) (bdList d b) (nthL (cellsOf a) k)
        (nthN (Ulist d a b) k) (nthN (Dllist d a) k) (zAcc (cfg d) (g1 b - 57 * b) (bdList d a) (bdList d b))
        (blk (cfg d) (zAcc (cfg d) (g1 b - 57 * b) (bdList d a) (bdList d b)) (g1 b - 57 * b)) = true :=
      tileOK_row (tiles_all hd a b ha hb) hka
    have hT : min (bdList d a).length (bdList d b).length ≤ 1023 :=
      le_trans (min_le_left _ _) (le_trans (len_le hd ha) (by norm_num))
    have hkK : 57 * a = 57 * b → k < g1 b - 57 * b := by
      intro h; have : a = b := by omega
      subst this; exact hka
    have hcl : nthL (cellsOf a) k = cellRow (57 * a + k) := by
      unfold cellRow; rw [show (57 * a + k) / 57 = a by omega, show (57 * a + k) % 57 = k by omega]
    have hB := cell_bound hd hi
    rw [← hcl] at hB
    have spec := rowOK_spec (cfg d) hc (57 * a) (57 * b) (g1 b - 57 * b) k (bdList d a) (bdList d b)
      (nthL (cellsOf a) k) (nthN (Ulist d a b) k) (nthN (Dllist d a) k) hT hkK hB hrow
    rw [hcl] at spec
    constructor
    · refine le_trans (le_of_eq ?_) spec.1
      apply Finset.sum_congr rfl; intro s hs
      have hs := Finset.mem_range.1 hs
      apply Finset.sum_congr rfl; intro m _
      rw [Rloc_eq hd ha hk (by unfold g1 at hs; omega) hs]
    · intro hba
      subst hba
      have h2 := spec.2 rfl
      rwa [Rloc_eq hd ha hk hk hka] at h2
  -- sum over the column groups
  have hU : (∑ b ∈ range 12, (nthN (Ulist d a b) k : Int)) ≤ 2 * (nthN (Dllist d a) k : Int) := by
    have h := bounds_all hd a ha
    unfold boundOK at h
    have h2 := (natAll_eq _ _).1 h k hk
    rw [Nat.ble_eq, natSum_eq, Nat.mul_eq] at h2
    exact_mod_cast h2
  rw [sum_groups (fun j => ∑ m ∈ range (cfg d).n, |Rg d m (57 * a + k) j|)]
  calc _ ≤ ∑ b ∈ range 12, (nthN (Ulist d a b) k : Int) :=
        Finset.sum_le_sum (fun b hb => (htile b (Finset.mem_range.1 hb)).1)
    _ ≤ 2 * (nthN (Dllist d a) k : Int) := hU
    _ ≤ 2 * Rg d 0 (57 * a + k) (57 * a + k) := by
        have := (htile a ha).2 rfl
        linarith

end F271
