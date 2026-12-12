import Folkman271.Blocks

/-!
# The blocks are positive semidefinite

A Hermitian matrix `M = ∑ₘ cₘ ωᵐ` (`cₘ` real, `|ω| = 1`) whose coefficient rows satisfy
`∑ⱼ ∑ₘ |cₘ i j| ≤ 2 c₀ i i` is positive semidefinite (`dd_psd`), and so is every Gram matrix `L L*`
(`gram_psd`).  With `s² Bk = Lk Lk* + Rk` (`Rk_eq`, `rows_dd`) every block `Bk k` is positive
semidefinite (`Bk_psd`).
-/

open Finset ComplexConjugate

noncomputable section

namespace F271

theorem re_sum_range (N : Nat) (f : Nat → ℂ) : (∑ i ∈ range N, f i).re = ∑ i ∈ range N, (f i).re := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Complex.add_re, ih]

theorem key_ineq (w : ℂ) (hw : Complex.normSq w = 1) (a b : ℂ) :
    |(conj a * w * b).re| ≤ (Complex.normSq a + Complex.normSq b) / 2 := by
  have hz : Complex.normSq (w * b) = Complex.normSq b := by rw [Complex.normSq_mul, hw, one_mul]
  have h1 := Complex.normSq_nonneg (a - w * b)
  have h2 := Complex.normSq_nonneg (a + w * b)
  rw [Complex.normSq_sub, hz] at h1
  rw [Complex.normSq_add, hz] at h2
  have he : (conj a * w * b).re = (a * conj (w * b)).re := by
    rw [← Complex.conj_re (a * conj (w * b)), map_mul, Complex.conj_conj, mul_assoc]
  rw [he, abs_le]
  constructor <;> linarith

theorem quad_term (nn : Nat) (w : ℂ) (c : Nat → ℝ) (a b : ℂ) :
    (conj a * (∑ m ∈ range nn, (c m : ℂ) * w ^ m) * b).re =
      ∑ m ∈ range nn, c m * (conj a * w ^ m * b).re := by
  rw [Finset.mul_sum, Finset.sum_mul, re_sum_range]
  apply Finset.sum_congr rfl; intro m _
  rw [show conj a * ((c m : ℂ) * w ^ m) * b = (c m : ℂ) * (conj a * w ^ m * b) by ring,
    Complex.re_ofReal_mul]

theorem T_bound (nn : Nat) (w : ℂ) (hw1 : ∀ m, Complex.normSq (w ^ m) = 1) (c : Nat → ℝ) (a b : ℂ) :
    |(conj a * (∑ m ∈ range nn, (c m : ℂ) * w ^ m) * b).re| ≤
      (∑ m ∈ range nn, |c m|) * ((Complex.normSq a + Complex.normSq b) / 2) := by
  rw [quad_term, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (key_ineq _ (hw1 m) a b) (abs_nonneg _)

theorem T_diag (nn : Nat) (hnn : 0 < nn) (w : ℂ) (hw2 : ∀ m, |(w ^ m).re| ≤ 1) (c : Nat → ℝ) (a : ℂ) :
    2 * c 0 * Complex.normSq a ≤
      (conj a * (∑ m ∈ range nn, (c m : ℂ) * w ^ m) * a).re +
        (∑ m ∈ range nn, |c m|) * Complex.normSq a := by
  rw [quad_term, Finset.sum_mul, ← Finset.sum_add_distrib]
  have hN := Complex.normSq_nonneg a
  have hre : ∀ m, (conj a * w ^ m * a).re = (w ^ m).re * Complex.normSq a := by
    intro m
    rw [show conj a * w ^ m * a = w ^ m * (conj a * a) by ring, ← Complex.normSq_eq_conj_mul_self,
      Complex.re_mul_ofReal]
  simp only [hre]
  have hf : ∀ m ∈ range nn, 0 ≤ c m * ((w ^ m).re * Complex.normSq a) + |c m| * Complex.normSq a := by
    intro m _
    have h1 := hw2 m
    have h2 : -|c m| ≤ c m * (w ^ m).re := by
      have h3 : |c m * (w ^ m).re| ≤ |c m| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
      exact (abs_le.1 h3).1
    nlinarith
  have h0 := Finset.single_le_sum hf (Finset.mem_range.2 hnn)
  simp only [pow_zero, Complex.one_re, one_mul] at h0
  have : c 0 ≤ |c 0| := le_abs_self _
  nlinarith

/-- The real part of `conj (y i) * M i j * y j`. -/
def Tq (M : Nat → Nat → ℂ) (y : Nat → ℂ) (i j : Nat) : ℝ := (conj (y i) * M i j * y j).re

/-- The sum of the absolute values of the coefficients of the entry `(i, j)`. -/
def rho (nn : Nat) (c : Nat → Nat → Nat → ℝ) (i j : Nat) : ℝ := ∑ m ∈ range nn, |c m i j|

/-- A Hermitian matrix with diagonally dominant coefficient rows is positive semidefinite. -/
theorem dd_psd (N nn : Nat) (hnn : 0 < nn) (w : ℂ) (hw1 : ∀ m, Complex.normSq (w ^ m) = 1)
    (hw2 : ∀ m, |(w ^ m).re| ≤ 1) (c : Nat → Nat → Nat → ℝ) (M : Nat → Nat → ℂ)
    (hM : ∀ i < N, ∀ j < N, M i j = ∑ m ∈ range nn, (c m i j : ℂ) * w ^ m)
    (hH : ∀ i < N, ∀ j < N, M j i = conj (M i j))
    (hdd : ∀ i < N, ∑ j ∈ range N, ∑ m ∈ range nn, |c m i j| ≤ 2 * c 0 i i) (y : Nat → ℂ) :
    0 ≤ (∑ i ∈ range N, ∑ j ∈ range N, conj (y i) * M i j * y j).re := by
  have hTs : ∀ i < N, ∀ j < N, Tq M y j i = Tq M y i j := by
    intro i hi j hj
    unfold Tq
    rw [hH i hi j hj, ← Complex.conj_re (conj (y i) * M i j * y j)]
    rw [show conj (conj (y i) * M i j * y j) = conj (y j) * conj (M i j) * y i by
      simp only [map_mul, Complex.conj_conj]; ring]
  have hTb : ∀ i < N, ∀ j < N, |Tq M y i j| ≤
      rho nn c i j * ((Complex.normSq (y i) + Complex.normSq (y j)) / 2) := by
    intro i hi j hj
    unfold Tq rho
    rw [hM i hi j hj]
    exact T_bound nn w hw1 (fun m => c m i j) (y i) (y j)
  have hE : ∀ i < N, ∀ j < N, 2 * (if i = j then 2 * c 0 i i * Complex.normSq (y i) else 0) ≤
      2 * Tq M y i j + rho nn c i j * Complex.normSq (y i) + rho nn c j i * Complex.normSq (y j) := by
    intro i hi j hj
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      subst hij
      have h := T_diag nn hnn w hw2 (fun m => c m i i) (y i)
      unfold Tq rho
      rw [hM i hi i hi]
      linarith
    · rw [ite_eq_right hij]
      have h1 := hTb i hi j hj
      have h2 := hTb j hj i hi
      rw [hTs i hi j hj] at h2
      have hNi : 0 ≤ Complex.normSq (y i) := Complex.normSq_nonneg _
      have hNj : 0 ≤ Complex.normSq (y j) := Complex.normSq_nonneg _
      have hρ1 : 0 ≤ rho nn c i j := Finset.sum_nonneg fun m _ => abs_nonneg _
      have hρ2 : 0 ≤ rho nn c j i := Finset.sum_nonneg fun m _ => abs_nonneg _
      rcases le_total (rho nn c i j) (rho nn c j i) with h | h
      · have h3 := (abs_le.1 h1).1
        nlinarith
      · have h3 := (abs_le.1 h2).1
        nlinarith
  have hsum : ∑ i ∈ range N, ∑ j ∈ range N,
        2 * (if i = j then 2 * c 0 i i * Complex.normSq (y i) else 0) ≤
      ∑ i ∈ range N, ∑ j ∈ range N, (2 * Tq M y i j + rho nn c i j * Complex.normSq (y i) +
        rho nn c j i * Complex.normSq (y j)) :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      hE i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)
  have hswap : ∑ i ∈ range N, ∑ j ∈ range N, rho nn c j i * Complex.normSq (y j) =
      ∑ i ∈ range N, ∑ j ∈ range N, rho nn c i j * Complex.normSq (y i) := Finset.sum_comm
  have hdiag : ∑ i ∈ range N, ∑ j ∈ range N,
        2 * (if i = j then 2 * c 0 i i * Complex.normSq (y i) else 0) =
      ∑ i ∈ range N, 2 * (2 * c 0 i i * Complex.normSq (y i)) := by
    apply Finset.sum_congr rfl; intro i hi
    rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left hi]
  have hsplit : ∑ i ∈ range N, ∑ j ∈ range N, (2 * Tq M y i j + rho nn c i j * Complex.normSq (y i) +
        rho nn c j i * Complex.normSq (y j)) =
      2 * ∑ i ∈ range N, ∑ j ∈ range N, Tq M y i j +
        ∑ i ∈ range N, ∑ j ∈ range N, rho nn c i j * Complex.normSq (y i) +
        ∑ i ∈ range N, ∑ j ∈ range N, rho nn c j i * Complex.normSq (y j) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrow : 0 ≤ ∑ i ∈ range N, (2 * (2 * c 0 i i * Complex.normSq (y i)) -
      2 * ∑ j ∈ range N, rho nn c i j * Complex.normSq (y i)) := by
    apply Finset.sum_nonneg; intro i hi
    rw [← Finset.sum_mul]
    have h := hdd i (Finset.mem_range.1 hi)
    have hN := Complex.normSq_nonneg (y i)
    unfold rho
    nlinarith
  have hre : (∑ i ∈ range N, ∑ j ∈ range N, conj (y i) * M i j * y j).re =
      ∑ i ∈ range N, ∑ j ∈ range N, Tq M y i j := by
    rw [re_sum_range]
    apply Finset.sum_congr rfl; intro i _
    rw [re_sum_range]
    rfl
  rw [hre]
  rw [hdiag, hsplit, hswap] at hsum
  rw [Finset.sum_sub_distrib] at hrow
  simp only [← Finset.mul_sum] at hsum hrow
  linarith

/-- Every Gram matrix `L L*` is positive semidefinite. -/
theorem gram_psd (N T : Nat) (L : Nat → Nat → ℂ) (y : Nat → ℂ) :
    0 ≤ (∑ i ∈ range N, ∑ j ∈ range N, conj (y i) * (∑ t ∈ range T, L i t * conj (L j t)) * y j).re := by
  have e1 : ∀ t, conj (∑ i ∈ range N, conj (y i) * L i t) = ∑ j ∈ range N, y j * conj (L j t) := by
    intro t
    rw [map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [map_mul, Complex.conj_conj, mul_comm]
  have hl : ∑ i ∈ range N, ∑ j ∈ range N, conj (y i) * (∑ t ∈ range T, L i t * conj (L j t)) * y j =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ t ∈ range T, conj (y i) * L i t * (y j * conj (L j t)) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro t _
    ring
  have hr : ∑ t ∈ range T, (∑ i ∈ range N, conj (y i) * L i t) * conj (∑ i ∈ range N, conj (y i) * L i t) =
      ∑ t ∈ range T, ∑ i ∈ range N, ∑ j ∈ range N, conj (y i) * L i t * (y j * conj (L j t)) := by
    apply Finset.sum_congr rfl; intro t _
    rw [e1, Finset.sum_mul_sum]
  have h : ∑ i ∈ range N, ∑ j ∈ range N, conj (y i) * (∑ t ∈ range T, L i t * conj (L j t)) * y j =
      ∑ t ∈ range T, (∑ i ∈ range N, conj (y i) * L i t) * conj (∑ i ∈ range N, conj (y i) * L i t) := by
    rw [hl, hr]
    calc ∑ i ∈ range N, ∑ j ∈ range N, ∑ t ∈ range T, conj (y i) * L i t * (y j * conj (L j t))
        = ∑ i ∈ range N, ∑ t ∈ range T, ∑ j ∈ range N, conj (y i) * L i t * (y j * conj (L j t)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ t ∈ range T, ∑ i ∈ range N, ∑ j ∈ range N, conj (y i) * L i t * (y j * conj (L j t)) :=
          Finset.sum_comm
  rw [h, re_sum_range]
  apply Finset.sum_nonneg; intro t _
  rw [Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- Every block `Bk k` is positive semidefinite. -/
theorem Bk_psd {k : Nat} (hk : k < 12) (y : Nat → ℂ) :
    0 ≤ (∑ i ∈ range 683, ∑ j ∈ range 683, conj (y i) * Bk k i j * y j).re := by
  have hd := dk_mem k
  have hc := cfgOK_of hd
  -- the remainder
  have hR : 0 ≤ (∑ i ∈ range 683, ∑ j ∈ range 683, conj (y i) * Rk k i j * y j).re := by
    apply dd_psd 683 (cfg (dk k)).n hc.n_pos (om k) (normSq_om_pow k) (re_om_pow_le k)
      (fun m i j => (Rg (dk k) m i j : ℝ)) (Rk k)
    · intro i hi j _
      rw [Rk_eq hk hi]
      apply Finset.sum_congr rfl; intro m _
      rw [Complex.ofReal_intCast]
    · intro i _ j _
      exact Rk_conj k i j
    · intro i hi
      have h := rows_dd hd hi
      have h2 : ((∑ j ∈ range 683, ∑ m ∈ range (cfg (dk k)).n, |Rg (dk k) m i j| : Int) : ℝ) ≤
          ((2 * Rg (dk k) 0 i i : Int) : ℝ) := Int.cast_le.2 h
      push_cast at h2
      exact h2
  -- the factor
  have hL := gram_psd 683 683 (Lk k) y
  -- s² Bk = Lk Lk* + Rk
  have hs : ((cfg (dk k)).s2 : ℝ) * (∑ i ∈ range 683, ∑ j ∈ range 683, conj (y i) * Bk k i j * y j).re =
      (∑ i ∈ range 683, ∑ j ∈ range 683, conj (y i) * (∑ t ∈ range 683, Lk k i t * conj (Lk k j t)) * y j).re +
        (∑ i ∈ range 683, ∑ j ∈ range 683, conj (y i) * Rk k i j * y j).re := by
    rw [← Complex.add_re, ← Complex.re_ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine congrArg Complex.re (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    unfold Rk LLk
    push_cast
    ring
  rw [cfg_s2 hd] at hs
  have h0 : (262144 : ℝ) * 0 ≤ (262144 : ℝ) *
      (∑ i ∈ range 683, ∑ j ∈ range 683, conj (y i) * Bk k i j * y j).re := by
    have hs' := hs
    push_cast at hs'
    rw [mul_zero, hs']
    exact add_nonneg hL hR
  exact le_of_mul_le_mul_left h0 (by norm_num)

end F271
