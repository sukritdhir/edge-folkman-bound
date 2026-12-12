import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Folkman288.PSD
import Folkman272.Defs
import Folkman272.Checks.Basic

/-!
# Positive semidefiniteness of the 129 × 129 blocks

For a block `a` with certificate `c`, let `D i t = Dm c i t` (entries below `2^24`) and
`L i t = D i t - 2^23`.  The kernel checks (`rowOK`) that `R = s² B_a - L Lᵀ` is diagonally dominant,
computing `L Lᵀ` from the packed numbers `colV c t = ∑ⱼ D j t β^j`:

* `prodP c i = ∑ₜ D i t · colV c t = ∑ⱼ (D Dᵀ) i j β^j`, and every entry of `D Dᵀ` is below `β = 2^64`,
  so the entry `(i, j)` is the `j`-th digit of `prodP c i` in base `β` (`Nent_eq`);
* `L Lᵀ = D Dᵀ - 2^23 (S i + S j) + 129 · 2^46` with the row sums `S` of `D` (`Mmat_eq`).

Then `s² yᵀ B_a y = yᵀ R y + ∑ₜ (∑ᵢ yᵢ L i t)² ≥ 0`.
-/

open Finset

namespace F272

/-! ## Sums of lists -/

theorem sum_list_range {M : Type*} [AddCommMonoid M] (n : Nat) (f : Nat → M) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-! ## Packing and digits in base `β = 2^64` -/

theorem β_eq : β = 2 ^ 64 := by decide

theorem β_pos : 0 < β := by decide

theorem packN_append (l₁ l₂ : List Nat) :
    packN (l₁ ++ l₂) = packN l₁ + β ^ l₁.length * packN l₂ := by
  induction l₁ with
  | nil => simp [packN]
  | cons v l ih =>
    simp only [List.cons_append, packN, ih, List.length_cons, pow_succ]
    ring

theorem packN_range (f : Nat → Nat) (n : Nat) :
    packN ((List.range n).map f) = ∑ j ∈ range n, f j * β ^ j := by
  induction n with
  | zero => simp [packN]
  | succ n ih =>
    rw [List.range_succ, List.map_append, packN_append, ih, List.length_map, List.length_range,
      Finset.sum_range_succ]
    simp [packN]
    ring

/-- The digits of a number written in base `β` with digits below `β`. -/
theorem digit_sum (a : Nat → Nat) (ha : ∀ j, a j < β) (n k : Nat) (hk : k < n) :
    (∑ j ∈ range n, a j * β ^ j) / β ^ k % β = a k := by
  induction k generalizing a n with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : ∑ j ∈ range (m + 1), a j * β ^ j = a 0 + β * ∑ j ∈ range m, a (j + 1) * β ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp
      · apply Finset.sum_congr rfl; intro j _; ring
    rw [e, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0)]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : ∑ j ∈ range (m + 1), a j * β ^ j = a 0 + β * ∑ j ∈ range m, a (j + 1) * β ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp
      · apply Finset.sum_congr rfl; intro j _; ring
    have e2 : (a 0 + β * ∑ j ∈ range m, a (j + 1) * β ^ j) / β = ∑ j ∈ range m, a (j + 1) * β ^ j := by
      rw [Nat.add_mul_div_left _ _ β_pos, Nat.div_eq_of_lt (ha 0), zero_add]
    rw [e, pow_succ', ← Nat.div_div_eq_div_mul, e2]
    exact ih (fun j => a (j + 1)) (fun j => ha (j + 1)) m (by omega)

/-! ## The entries of `D Dᵀ` -/

theorem Dm_lt (c : List Nat) (i t : Nat) : Dm c i t < 16777216 := by
  unfold Dm
  split_ifs
  · exact Nat.mod_lt _ (by decide)
  · decide

/-- The entries of `D Dᵀ`. -/
def Nmat (c : List Nat) (i j : Nat) : Nat := ∑ t ∈ range 129, Dm c i t * Dm c j t

theorem Nmat_lt (c : List Nat) (i j : Nat) : Nmat c i j < β := by
  have h : Nmat c i j ≤ ∑ _t ∈ range 129, 16777215 * 16777215 := by
    apply Finset.sum_le_sum; intro t _
    exact Nat.mul_le_mul (Nat.le_of_lt_succ (Dm_lt c i t)) (Nat.le_of_lt_succ (Dm_lt c j t))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at h
  exact lt_of_le_of_lt h (by decide)

theorem prodP_eq (c : List Nat) (i : Nat) : prodP c i = ∑ j ∈ range 129, Nmat c i j * β ^ j := by
  unfold prodP colV
  rw [sum_list_range]
  simp only [packN_range, Finset.mul_sum, Nmat, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro t _
  ring

theorem Nent_eq (c : List Nat) (i : Nat) {j : Nat} (hj : j < 129) : Nent c i j = Nmat c i j := by
  unfold Nent F288.fld
  rw [Nat.shiftRight_eq_div_pow, pow_mul, ← β_eq, prodP_eq]
  exact digit_sum (Nmat c i) (Nmat_lt c i) 129 j hj

theorem Ssum_eq (c : List Nat) (i : Nat) : Ssum c i = ∑ t ∈ range 129, Dm c i t := by
  unfold Ssum; rw [sum_list_range]

/-! ## The matrices `L Lᵀ` and `R` -/

/-- The entries of the factor `L = D - 2^23`. -/
def Lm (c : List Nat) (i t : Nat) : Int := (Dm c i t : Int) - 8388608

/-- `L Lᵀ`. -/
def Mmat (c : List Nat) (i j : Nat) : Int := ∑ t ∈ range 129, Lm c i t * Lm c j t

theorem Mmat_eq (c : List Nat) (i j : Nat) :
    Mmat c i j = (Nmat c i j : Int) - 8388608 * ((Ssum c i : Int) + Ssum c j) + 129 * 8388608 ^ 2 := by
  unfold Mmat Lm Nmat
  rw [Ssum_eq, Ssum_eq]
  push_cast
  have e : ∀ t ∈ range 129, ((Dm c i t : Int) - 8388608) * ((Dm c j t : Int) - 8388608) =
      (Dm c i t : Int) * Dm c j t - 8388608 * Dm c i t - 8388608 * Dm c j t + 8388608 ^ 2 := by
    intro t _; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem Mmat_symm (c : List Nat) (i j : Nat) : Mmat c i j = Mmat c j i := by
  unfold Mmat
  apply Finset.sum_congr rfl; intro t _; ring

/-- `L Lᵀ` is positive semidefinite (a Gram matrix). -/
theorem Mmat_psd (c : List Nat) (y : Nat → Int) :
    0 ≤ ∑ i ∈ range 129, ∑ j ∈ range 129, y i * Mmat c i j * y j := by
  have e : ∑ t ∈ range 129, (∑ i ∈ range 129, y i * Lm c i t) * (∑ j ∈ range 129, y j * Lm c j t) =
      ∑ i ∈ range 129, ∑ j ∈ range 129, y i * Mmat c i j * y j := by
    calc ∑ t ∈ range 129, (∑ i ∈ range 129, y i * Lm c i t) * (∑ j ∈ range 129, y j * Lm c j t)
        = ∑ t ∈ range 129, ∑ i ∈ range 129, ∑ j ∈ range 129, (y i * Lm c i t) * (y j * Lm c j t) := by
          apply Finset.sum_congr rfl; intro t _; exact Finset.sum_mul_sum _ _ _ _
      _ = ∑ i ∈ range 129, ∑ t ∈ range 129, ∑ j ∈ range 129, (y i * Lm c i t) * (y j * Lm c j t) :=
          Finset.sum_comm
      _ = ∑ i ∈ range 129, ∑ j ∈ range 129, ∑ t ∈ range 129, (y i * Lm c i t) * (y j * Lm c j t) := by
          apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = ∑ i ∈ range 129, ∑ j ∈ range 129, y i * Mmat c i j * y j := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          unfold Mmat
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro t _
          ring
  rw [← e]
  exact Finset.sum_nonneg fun t _ => mul_self_nonneg _

/-- The positive and negative parts of the block entries. -/
theorem list_chi (a : Nat) (l : List (Nat × Nat)) :
    (l.map fun kw => (kw.2 : Int) * F288.chi a kw.1).sum =
      (((l.map fun kw => if F288.parTab.testBit (a &&& kw.1) then 0 else kw.2).sum : Nat) : Int) -
        (((l.map fun kw => if F288.parTab.testBit (a &&& kw.1) then kw.2 else 0).sum : Nat) : Int) := by
  induction l with
  | nil => simp
  | cons kw l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    unfold F288.chi
    split_ifs <;> push_cast <;> ring

theorem Bent_eq (a i j : Nat) : Bent a i j = (Bp a i j : Int) - Bn a i j := by
  unfold Bent Bp Bn
  rw [list_chi]
  split_ifs <;> push_cast <;> ring

theorem cell_symm {i j : Nat} (hi : i < 129) (hj : j < 129) : cell i j = cell j i := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 cellSymCheck_eq i (List.mem_range.2 hi)) j
    (List.mem_range.2 hj)
  simpa using h

theorem Bent_symm {a i j : Nat} (hi : i < 129) (hj : j < 129) : Bent a i j = Bent a j i := by
  unfold Bent
  rw [cell_symm hi hj]
  by_cases h : i = j
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- `R = s² B_a - L Lᵀ`. -/
def Rm (a : Nat) (c : List Nat) (i j : Nat) : Int := 65536 * Bent a i j - Mmat c i j

theorem Rm_eq (a : Nat) (c : List Nat) (i : Nat) {j : Nat} (hj : j < 129) :
    Rm a c i j = (Pe a c i j : Int) - Qe a c i j := by
  unfold Rm Pe Qe s2N hOff
  rw [Bent_eq, Mmat_eq, Nent_eq c i hj]
  push_cast
  ring

theorem Rm_symm (a : Nat) (c : List Nat) {i j : Nat} (hi : i < 129) (hj : j < 129) :
    Rm a c i j = Rm a c j i := by
  unfold Rm
  rw [Bent_symm hi hj, Mmat_symm]

theorem tsub_abs (P Q : Nat) : (((P - Q) + (Q - P) : Nat) : Int) = |(P : Int) - Q| := by
  rcases le_total P Q with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-- The kernel check of a row gives diagonal dominance of that row of `R`. -/
theorem row_dd {a : Nat} {c : List Nat} {i : Nat} (hi : i < 129) (h : rowOK a c i = true) :
    ∑ j ∈ range 129, |Rm a c i j| ≤ 2 * Rm a c i i := by
  unfold rowOK at h
  rw [decide_eq_true_eq, sum_list_range] at h
  have hS : ((∑ j ∈ range 129, ((Pe a c i j - Qe a c i j) + (Qe a c i j - Pe a c i j)) : Nat) : Int) =
      ∑ j ∈ range 129, |Rm a c i j| := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro j hj
    rw [Rm_eq a c i (Finset.mem_range.1 hj), ← tsub_abs]
  have hC := Nat.cast_le (α := Int) |>.2 h
  rw [hS] at hC
  have hii := Rm_eq a c i hi (j := i)
  by_cases hPQ : Qe a c i i ≤ Pe a c i i
  · have e : (((2 * (Pe a c i i - Qe a c i i)) : Nat) : Int) = 2 * Rm a c i i := by
      rw [hii]; push_cast [Nat.cast_sub hPQ]; ring
    rw [e] at hC; exact hC
  · exfalso
    have e : (2 * (Pe a c i i - Qe a c i i)) = 0 := by omega
    rw [e, Nat.cast_zero] at hC
    have h1 : |Rm a c i i| ≤ ∑ j ∈ range 129, |Rm a c i j| :=
      Finset.single_le_sum (f := fun j => |Rm a c i j|) (fun j _ => abs_nonneg _) (Finset.mem_range.2 hi)
    have h2 : 0 < |Rm a c i i| := by
      rw [hii]; apply abs_pos.2; omega
    linarith

/-! ## The blocks are positive semidefinite -/

/-- The block `a` of the matrix of Lemma 3 is positive semidefinite. -/
def PSDBlock (a : Nat) : Prop :=
  ∀ y : Nat → Int, 0 ≤ ∑ i ∈ range 129, ∑ j ∈ range 129, y i * Bent a i j * y j

theorem psd_of_rows (a : Nat) (c : List Nat) (h : ∀ i < 129, rowOK a c i = true) : PSDBlock a := by
  intro y
  have hR : 0 ≤ ∑ i ∈ range 129, ∑ j ∈ range 129, y i * Rm a c i j * y j := by
    apply F288.dd_psd 129 (Rm a c) _ y
    intro i hi
    have hsym : ∑ j ∈ range 129, |Rm a c j i| = ∑ j ∈ range 129, |Rm a c i j| := by
      apply Finset.sum_congr rfl; intro j hj
      rw [Rm_symm a c (Finset.mem_range.1 hj) hi]
    rw [hsym]
    have := row_dd hi (h i hi)
    linarith
  have hM := Mmat_psd c y
  have e : ∑ i ∈ range 129, ∑ j ∈ range 129, y i * Rm a c i j * y j +
      ∑ i ∈ range 129, ∑ j ∈ range 129, y i * Mmat c i j * y j =
      65536 * ∑ i ∈ range 129, ∑ j ∈ range 129, y i * Bent a i j * y j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    unfold Rm; ring
  linarith

theorem psd_of_halves {a : Nat} {c : List Nat} (h₁ : blockPart a c 0 65 = true)
    (h₂ : blockPart a c 65 64 = true) : PSDBlock a := by
  apply psd_of_rows a c
  intro i hi
  by_cases h : i < 65
  · exact List.all_eq_true.1 h₁ i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact List.all_eq_true.1 h₂ i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end F272
