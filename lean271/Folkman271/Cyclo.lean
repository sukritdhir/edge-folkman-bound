import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Folkman271.Rows

/-!
# A primitive twelfth root of unity

`ζ = (√3 + i)/2` satisfies `ζ⁴ = ζ² - 1` and `conj ζ = ζ¹¹`.  Every power of `ζ` is an integer
combination of `1, ζ, ζ², ζ³` (`zeta_red`), with the coordinates `pwz C12 e m` of the configuration
`C12`.  For `k < 12` the root `ω k = ζ^(11 k)` (a primitive `d`-th root of unity, `d = dk k`) satisfies
`ω^e = ∑_{m < n} pwz (cfg d) e m · ω^m` (`omega_red`); these identities are reduced to finite checks
by `decide`.
-/

open Finset ComplexConjugate

noncomputable section

namespace F271

/-! ## The square root of 3 -/

theorem exists_sqrt3 : ∃ a : ℝ, 0 < a ∧ a ^ 2 = 3 := by
  let S : Set ℝ := {x | x ^ 2 ≤ 3}
  have hne : S.Nonempty := ⟨1, by show (1 : ℝ) ^ 2 ≤ 3; norm_num⟩
  have hbdd : BddAbove S := ⟨2, fun x hx => by
    have hx : x ^ 2 ≤ 3 := hx
    nlinarith⟩
  obtain ⟨a, ha⟩ := Real.exists_isLUB hne hbdd
  have h1 : 1 ≤ a := ha.1 (show (1 : ℝ) ^ 2 ≤ 3 by norm_num)
  have h2 : a ≤ 2 := ha.2 (fun x hx => by
    have hx : x ^ 2 ≤ 3 := hx
    nlinarith)
  refine ⟨a, by linarith, ?_⟩
  rcases lt_trichotomy (a ^ 2) 3 with h | h | h
  · exfalso
    have hε : 0 < (3 - a ^ 2) / 5 := by linarith
    have hε1 : (3 - a ^ 2) / 5 ≤ 1 := by nlinarith
    have hmem : a + (3 - a ^ 2) / 5 ∈ S := by
      show (a + (3 - a ^ 2) / 5) ^ 2 ≤ 3
      nlinarith
    have := ha.1 hmem
    linarith
  · exact h
  · exfalso
    have hε : 0 < (a ^ 2 - 3) / 4 := by linarith
    have hε1 : (a ^ 2 - 3) / 4 ≤ 1 / 4 := by nlinarith
    have hub : a - (a ^ 2 - 3) / 4 ∈ upperBounds S := by
      intro x hx
      have hx : x ^ 2 ≤ 3 := hx
      exact not_lt.1 fun hlt => by nlinarith
    have := ha.2 hub
    linarith

/-- `√3`. -/
def s3 : ℝ := Classical.choose exists_sqrt3

theorem s3_sq : s3 ^ 2 = 3 := (Classical.choose_spec exists_sqrt3).2

/-! ## The root `ζ` -/

/-- The primitive twelfth root of unity `ζ = (√3 + i)/2`. -/
def ζ : ℂ := ⟨s3 / 2, 1 / 2⟩

theorem ζ_sq : ζ ^ 2 = ⟨1 / 2, s3 / 2⟩ := by
  apply Complex.ext
  · simp only [ζ, sq, Complex.mul_re]; nlinarith [s3_sq]
  · simp only [ζ, sq, Complex.mul_im]; ring

theorem ζ_cube : ζ ^ 3 = ⟨0, 1⟩ := by
  rw [pow_succ, ζ_sq]
  apply Complex.ext
  · simp only [ζ, Complex.mul_re]; ring
  · simp only [ζ, Complex.mul_im]; nlinarith [s3_sq]

/-- `ζ⁴ = ζ² - 1`. -/
theorem ζ_four : ζ ^ 4 = ζ ^ 2 - 1 := by
  rw [show ζ ^ 4 = ζ ^ 3 * ζ by ring, ζ_cube, ζ_sq]
  apply Complex.ext
  · simp only [ζ, Complex.mul_re, Complex.sub_re, Complex.one_re]; ring
  · simp only [ζ, Complex.mul_im, Complex.sub_im, Complex.one_im]; ring

theorem ζ_conj : conj ζ = ζ - ζ ^ 3 := by
  rw [ζ_cube]
  apply Complex.ext
  · simp only [ζ, Complex.conj_re, Complex.sub_re]; ring
  · simp only [ζ, Complex.conj_im, Complex.sub_im]; ring

theorem ζ_pow_12 : ζ ^ 12 = 1 := by
  linear_combination (ζ ^ 8 + ζ ^ 6 - ζ ^ 2 - 1) * ζ_four

theorem ζ_pow_mod (a : Nat) : ζ ^ a = ζ ^ (a % 12) := by
  conv_lhs => rw [← Nat.div_add_mod a 12, pow_add, pow_mul, ζ_pow_12, one_pow, one_mul]

/-! ## Coordinates of the powers -/

/-- The table of `C12` is the table of the powers of a root of `X⁴ - X² + 1`. -/
def redCheck12 : Bool :=
  (List.range 4).all (fun m => pwz C12 0 m == if m = 0 then 1 else 0) &&
  (List.range 11).all fun e =>
    pwz C12 (e + 1) 0 == -pwz C12 e 3 && pwz C12 (e + 1) 1 == pwz C12 e 0 &&
    pwz C12 (e + 1) 2 == pwz C12 e 1 + pwz C12 e 3 && pwz C12 (e + 1) 3 == pwz C12 e 2

theorem redCheck12_eq : redCheck12 = true := by decide

theorem sum4 (f : Nat → ℂ) : ∑ m ∈ range 4, f m = f 0 + f 1 + f 2 + f 3 := by
  simp [Finset.sum_range_succ]

theorem zeta_red_lt (e : Nat) (he : e < 12) : ζ ^ e = ∑ m ∈ range 4, (pwz C12 e m : ℂ) * ζ ^ m := by
  have h := redCheck12_eq
  unfold redCheck12 at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨h0, hs⟩ := h
  induction e with
  | zero =>
    rw [sum4]
    have e0 := h0 0 (by simp); have e1 := h0 1 (by simp); have e2 := h0 2 (by simp); have e3 := h0 3 (by simp)
    simp only [beq_iff_eq] at e0 e1 e2 e3
    rw [e0, e1, e2, e3]; norm_num
  | succ e ih =>
    have hs' := hs e (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at hs'
    obtain ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ := hs'
    rw [pow_succ, ih (by omega), sum4, sum4, a0, a1, a2, a3]
    push_cast
    linear_combination (pwz C12 e 3 : ℂ) * ζ_four

/-- Every power of `ζ` in the basis `1, ζ, ζ², ζ³`. -/
theorem zeta_red (a : Nat) : ζ ^ a = ∑ m ∈ range 4, (pwz C12 (a % 12) m : ℂ) * ζ ^ m := by
  rw [ζ_pow_mod, zeta_red_lt _ (Nat.mod_lt _ (by norm_num))]

theorem conj_zeta_pow (a : Nat) : conj (ζ ^ a) = ζ ^ (11 * a) := by
  have h11 : ζ ^ 11 = ζ - ζ ^ 3 := by
    rw [zeta_red_lt 11 (by norm_num), sum4]
    have : pwz C12 11 0 = 0 ∧ pwz C12 11 1 = 1 ∧ pwz C12 11 2 = 0 ∧ pwz C12 11 3 = -1 := by decide
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2]; push_cast; ring
  rw [map_pow, ζ_conj, ← h11, ← pow_mul]

theorem normSq_zeta : Complex.normSq ζ = 1 := by
  rw [Complex.normSq_apply]; simp only [ζ]; nlinarith [s3_sq]

theorem normSq_zeta_pow (a : Nat) : Complex.normSq (ζ ^ a) = 1 := by
  rw [map_pow, normSq_zeta, one_pow]

theorem re_zeta_pow_le (a : Nat) : |(ζ ^ a).re| ≤ 1 := by
  have h := Complex.re_sq_le_normSq (ζ ^ a)
  rw [normSq_zeta_pow] at h
  rw [abs_le]; constructor <;> nlinarith

/-! ## The roots of the frequencies -/

/-- The block certificate of the frequency `k`: `ω k` is a primitive `dk k`-th root of unity. -/
def dk (k : Nat) : Nat :=
  match k with
  | 0 => 1 | 6 => 2 | 4 => 3 | 8 => 3 | 3 => 4 | 9 => 4 | 2 => 6 | 10 => 6 | _ => 12

theorem dk_mem (k : Nat) : dk k ∈ dList := by
  unfold dk dList; split <;> simp

/-- The root `ζ^(11 k) = ζ^(-k)` of the frequency `k`. -/
def om (k : Nat) : ℂ := ζ ^ (11 * k)

theorem sum_list_range' {M : Type*} [AddCommMonoid M] (n : Nat) (f : Nat → M) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The coordinates of the powers of `ω k` in the configuration of `dk k`. -/
def omCheck : Bool :=
  (List.range 12).all fun k => (List.range 12).all fun e => (List.range 4).all fun m' =>
    pwz C12 (11 * k * e % 12) m' ==
      ((List.range (cfg (dk k)).n).map fun m => pwz (cfg (dk k)) e m * pwz C12 (11 * k * m % 12) m').sum

theorem omCheck_eq : omCheck = true := by decide

theorem om_red {k : Nat} (hk : k < 12) {e : Nat} (he : e < 12) :
    om k ^ e = ∑ m ∈ range (cfg (dk k)).n, (pwz (cfg (dk k)) e m : ℂ) * om k ^ m := by
  have h := omCheck_eq
  unfold omCheck at h
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h k (List.mem_range.2 hk)) e
    (List.mem_range.2 he))
  have hR : ∀ m, om k ^ m = ∑ m' ∈ range 4, (pwz C12 (11 * k * m % 12) m' : ℂ) * ζ ^ m' := by
    intro m; unfold om; rw [← pow_mul, zeta_red]
  rw [hR e]
  simp_rw [hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m' hm'
  have h3 := h2 m' (List.mem_range.2 (Finset.mem_range.1 hm'))
  rw [beq_iff_eq, sum_list_range'] at h3
  rw [h3]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro m _
  ring

theorem om_pow_12 (k : Nat) : om k ^ 12 = 1 := by
  unfold om; rw [← pow_mul, ζ_pow_mod, show 11 * k * 12 % 12 = 0 by omega, pow_zero]

theorem om_pow_mod (k a : Nat) : om k ^ a = om k ^ (a % 12) := by
  conv_lhs => rw [← Nat.div_add_mod a 12, pow_add, pow_mul, om_pow_12, one_pow, one_mul]

theorem conj_om (k : Nat) : conj (om k) = om k ^ 11 := by
  unfold om; rw [conj_zeta_pow, ← pow_mul]; ring_nf

theorem conj_om_pow (k a : Nat) : conj (om k ^ a) = om k ^ (11 * a) := by
  rw [map_pow, conj_om, ← pow_mul]

theorem normSq_om_pow (k a : Nat) : Complex.normSq (om k ^ a) = 1 := by
  unfold om; rw [← pow_mul, normSq_zeta_pow]

theorem re_om_pow_le (k a : Nat) : |(om k ^ a).re| ≤ 1 := by
  unfold om; rw [← pow_mul]; exact re_zeta_pow_le _

end F271
