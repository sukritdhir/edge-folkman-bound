import Folkman271.PSD

/-!
# The quadratic form of Lemma 3 and its decomposition over `Z/12`

`Qt x = ∑ d · x² + 3 ∑ w · (pairwise products over the lifted triangles)` in the variables `x g i`
(`g < 12`, `i < 683`), where the edge orbit `i` has the number `dOf i` and the triangle orbit `r` the
weight `wOf r`.  With the Fourier transform `xhat x k i = ∑_g x g i ζ^(k g)`,
`24 · Qt x = ∑ₖ ∑ᵢ ∑ⱼ conj (xhat x k i) · Bk k i j · xhat x k j`, so `Qt x ≥ 0` by `Bk_psd`.
-/

open Finset ComplexConjugate

noncomputable section

namespace F271

open F288 (Tri)

/-! ## The quadratic form -/

def pairSum (x1 x2 x3 : Int) : Int := x1 * x2 + x1 * x3 + x2 * x3

/-- The sum of the pairwise products of the coordinates of the lifted triangle `g · t`. -/
def liftTerm (x : Nat → Nat → Int) (g : Nat) (t : Tri) : Int :=
  pairSum (x (gadd g t.k1) t.i1) (x (gadd g t.k2) t.i2) (x (gadd g t.k3) t.i3)

/-- The quadratic form of Lemma 3 on the lifted coordinates. -/
def Qt (x : Nat → Nat → Int) : Int :=
  ∑ g ∈ range 12, ∑ i ∈ range 683, (dOf i : Int) * x g i ^ 2 +
    3 * ∑ g ∈ range 12, ∑ r ∈ range 3031, (wOf r : Int) * liftTerm x g (triAt r)

/-- The Fourier transform of the coordinates. -/
def xhat (x : Nat → Nat → Int) (k i : Nat) : ℂ := ∑ g ∈ range 12, (x g i : ℂ) * ζ ^ (k * g)

/-! ## Sums of the powers of the root -/

/-- The coordinates of `∑ₖ ζ^(k J)` (checked by `decide`). -/
def geoCheck : Bool :=
  (List.range 12).all fun J => (List.range 4).all fun m =>
    ((List.range 12).map fun k => pwz C12 (k * J % 12) m).sum == if J = 0 ∧ m = 0 then 12 else 0

theorem geoCheck_eq : geoCheck = true := by decide

theorem geo_sum (J : Nat) : ∑ k ∈ range 12, ζ ^ (k * J) = if J % 12 = 0 then 12 else 0 := by
  have h := geoCheck_eq
  unfold geoCheck at h
  have h2 := List.all_eq_true.1 h (J % 12) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  have hR : ∀ k, ζ ^ (k * J) = ∑ m ∈ range 4, (pwz C12 (k * (J % 12) % 12) m : ℂ) * ζ ^ m := by
    intro k
    rw [zeta_red, show k * J % 12 = k * (J % 12) % 12 by
      rw [Nat.mul_mod, Nat.mul_mod k (J % 12), Nat.mod_mod]]
  simp_rw [hR]
  rw [Finset.sum_comm]
  have h3 : ∀ m ∈ range 4, ∑ k ∈ range 12, (pwz C12 (k * (J % 12) % 12) m : ℂ) * ζ ^ m =
      (if J % 12 = 0 ∧ m = 0 then 12 else 0 : ℂ) * ζ ^ m := by
    intro m hm
    have h4 := List.all_eq_true.1 h2 m (List.mem_range.2 (Finset.mem_range.1 hm))
    rw [beq_iff_eq, sum_list_range'] at h4
    have h5 : ∑ k ∈ range 12, (pwz C12 (k * (J % 12) % 12) m : ℂ) =
        (if J % 12 = 0 ∧ m = 0 then 12 else 0 : ℂ) := by
      have h6 := congrArg (fun z : Int => (z : ℂ)) h4
      simp only [Int.cast_sum] at h6
      rw [h6]
      split_ifs <;> simp
    rw [← Finset.sum_mul, h5]
  rw [Finset.sum_congr rfl h3]
  by_cases hz : J % 12 = 0
  · rw [ite_eq_left hz, Finset.sum_eq_single 0]
    · simp [hz]
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_range.2 (by norm_num)) h
  · rw [ite_eq_right hz]
    apply Finset.sum_eq_zero; intro m _
    simp [hz]

/-- Parseval's identity for the shift by `e`. -/
theorem parseval (x : Nat → Nat → Int) (i j e : Nat) :
    ∑ k ∈ range 12, om k ^ e * conj (xhat x k i) * xhat x k j =
      12 * ∑ g ∈ range 12, (x g i : ℂ) * x ((g + e) % 12) j := by
  have hc : ∀ k, conj (xhat x k i) = ∑ g ∈ range 12, (x g i : ℂ) * ζ ^ (11 * (k * g)) := by
    intro k
    unfold xhat
    rw [map_sum]
    apply Finset.sum_congr rfl; intro g _
    rw [map_mul, map_intCast, conj_zeta_pow]
  have hk : ∀ k, om k ^ e * conj (xhat x k i) * xhat x k j =
      ∑ g ∈ range 12, ∑ g' ∈ range 12, (x g i : ℂ) * x g' j * ζ ^ (k * (11 * e + 11 * g + g')) := by
    intro k
    rw [hc]
    unfold xhat om
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g' _
    rw [show k * (11 * e + 11 * g + g') = 11 * k * e + 11 * (k * g) + k * g' by ring, pow_add, pow_add,
      pow_mul]
    ring
  rw [Finset.sum_congr rfl fun k _ => hk k]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro g hg
  have hg' := Finset.mem_range.1 hg
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp_rw [geo_sum]
  rw [Finset.sum_eq_single ((g + e) % 12)]
  · have h0 : (11 * e + 11 * g + (g + e) % 12) % 12 = 0 := by omega
    rw [ite_eq_left h0]; ring
  · intro g' hg2 hne
    have h1 := Finset.mem_range.1 hg2
    have h0 : ¬ (11 * e + 11 * g + g') % 12 = 0 := by omega
    rw [ite_eq_right h0, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) h

theorem sum_shift (f : Nat → ℂ) (a : Nat) : ∑ g ∈ range 12, f ((g + a) % 12) = ∑ g ∈ range 12, f g := by
  apply Finset.sum_nbij' (fun g => (g + a) % 12) (fun g => (g + 12 - a % 12) % 12)
  · intro b hb; simp only [Finset.mem_range] at hb ⊢; omega
  · intro b hb; simp only [Finset.mem_range] at hb ⊢; omega
  · intro b hb; simp only [Finset.mem_range] at hb; omega
  · intro b hb; simp only [Finset.mem_range] at hb; omega
  · intro b _; rfl

/-- The Fourier form of the sum over the lifts of one ordered pair of edges. -/
theorem pair_fourier (x : Nat → Nat → Int) {ka kb : Nat} (ha : ka < 12) (hb : kb < 12) (ia ib : Nat) :
    ∑ k ∈ range 12, om k ^ ((kb + 12 - ka) % 12) * conj (xhat x k ia) * xhat x k ib =
      12 * ∑ g ∈ range 12, (x (gadd g ka) ia : ℂ) * x (gadd g kb) ib := by
  rw [parseval]
  congr 1
  rw [← sum_shift (fun g => (x g ia : ℂ) * x ((g + (kb + 12 - ka) % 12) % 12) ib) ka]
  apply Finset.sum_congr rfl; intro g _
  unfold gadd
  rw [show ((g + ka) % 12 + (kb + 12 - ka) % 12) % 12 = (g + kb) % 12 by omega]

/-! ## The blocks of the form -/

theorem collapse (N : Nat) (y : Nat → ℂ) {ia ib : Nat} (ha : ia < N) (hb : ib < N) (v : ℂ) :
    ∑ i ∈ range N, ∑ j ∈ range N, conj (y i) * (if ia = i ∧ ib = j then v else 0) * y j =
      conj (y ia) * v * y ib := by
  rw [Finset.sum_eq_single ia]
  · rw [Finset.sum_eq_single ib]
    · have h : ia = ia ∧ ib = ib := ⟨rfl, rfl⟩
      rw [ite_eq_left h]
    · intro j _ hj
      have h : ¬(ia = ia ∧ ib = j) := fun h => hj h.2.symm
      rw [ite_eq_right h, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 hb) h
  · intro i _ hi
    apply Finset.sum_eq_zero; intro j _
    have h : ¬(ia = i ∧ ib = j) := fun h => hi h.1.symm
    rw [ite_eq_right h, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 ha) h

/-- The form of the contribution of one triangle orbit. -/
theorem tri_collapse (y : Nat → ℂ) (w : ℂ) {r : Nat} (hr : r < 3031) :
    ∑ i ∈ range 683, ∑ j ∈ range 683, conj (y i) * triB w i j (triAt r) * y j =
      ((pairs6 (triAt r)).map fun pr => conj (y pr.2.1) * w ^ pexp pr * y pr.2.2.2).sum := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := tri_bounds hr
  unfold triB pairs6
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add, add_mul,
    Finset.sum_add_distrib]
  unfold pval
  rw [collapse 683 y h1 h2, collapse 683 y h2 h1, collapse 683 y h1 h3, collapse 683 y h3 h1,
    collapse 683 y h2 h3, collapse 683 y h3 h2]

/-- The Fourier form of the contribution of one triangle orbit. -/
theorem tri_fourier (x : Nat → Nat → Int) {r : Nat} (hr : r < 3031) :
    ∑ k ∈ range 12, ∑ i ∈ range 683, ∑ j ∈ range 683,
        conj (xhat x k i) * triB (om k) i j (triAt r) * xhat x k j =
      24 * ∑ g ∈ range 12, (liftTerm x g (triAt r) : ℂ) := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := tri_bounds hr
  simp_rw [tri_collapse _ _ hr]
  unfold pairs6 pexp
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.sum_add_distrib]
  have e : ∀ ka kb ia ib, ka < 12 → kb < 12 →
      ∑ k ∈ range 12, conj (xhat x k ia) * om k ^ ((kb + 12 - ka) % 12) * xhat x k ib =
        12 * ∑ g ∈ range 12, (x (gadd g ka) ia : ℂ) * x (gadd g kb) ib := by
    intro ka kb ia ib ha hb
    rw [← pair_fourier x ha hb ia ib]
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [e _ _ _ _ h1 h2, e _ _ _ _ h2 h1, e _ _ _ _ h1 h3, e _ _ _ _ h3 h1, e _ _ _ _ h2 h3, e _ _ _ _ h3 h2]
  unfold liftTerm pairSum
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro g _
  ring

/-- The diagonal part. -/
theorem diag_fourier (x : Nat → Nat → Int) (i : Nat) :
    ∑ k ∈ range 12, conj (xhat x k i) * xhat x k i = 12 * ∑ g ∈ range 12, (x g i : ℂ) ^ 2 := by
  have h := parseval x i i 0
  simp only [pow_zero, one_mul, add_zero] at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl; intro g hg
  rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hg), sq]

/-- The block form of the frequency `k`. -/
theorem block_expand (y : Nat → ℂ) (k : Nat) :
    ∑ i ∈ range 683, ∑ j ∈ range 683, conj (y i) * Bk k i j * y j =
      ∑ i ∈ range 683, 2 * (dOf i : ℂ) * (conj (y i) * y i) +
        3 * ∑ r ∈ range 3031, (wOf r : ℂ) *
          ∑ i ∈ range 683, ∑ j ∈ range 683, conj (y i) * triB (om k) i j (triAt r) * y j := by
  unfold Bk
  have e1 : ∀ i j, conj (y i) * ((if i = j then 2 * (dOf i : ℂ) else 0) +
      3 * ∑ r ∈ range 3031, (wOf r : ℂ) * triB (om k) i j (triAt r)) * y j =
      (if i = j then 2 * (dOf i : ℂ) * (conj (y i) * y i) else 0) +
        3 * ∑ r ∈ range 3031, (wOf r : ℂ) * (conj (y i) * triB (om k) i j (triAt r) * y j) := by
    intro i j
    have e0 : ∀ (D S : ℂ), conj (y i) * (D + 3 * S) * y j = conj (y i) * D * y j + 3 * (conj (y i) * S * y j) := by
      intro D S; ring
    have hA : conj (y i) * (if i = j then 2 * (dOf i : ℂ) else 0) * y j =
        (if i = j then 2 * (dOf i : ℂ) * (conj (y i) * y i) else 0) := by
      by_cases h : i = j
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right h, ite_eq_right h]; ring
    have hS : conj (y i) * (∑ r ∈ range 3031, (wOf r : ℂ) * triB (om k) i j (triAt r)) * y j =
        ∑ r ∈ range 3031, (wOf r : ℂ) * (conj (y i) * triB (om k) i j (triAt r) * y j) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [e0, hA, hS]
  simp only [e1, Finset.sum_add_distrib]
  have hD : ∑ i ∈ range 683, ∑ j ∈ range 683,
      (if i = j then 2 * (dOf i : ℂ) * (conj (y i) * y i) else 0) =
      ∑ i ∈ range 683, 2 * (dOf i : ℂ) * (conj (y i) * y i) :=
    Finset.sum_congr rfl fun i hi => by rw [Finset.sum_ite_eq, ite_eq_left hi]
  have hT : ∑ i ∈ range 683, ∑ j ∈ range 683, 3 * ∑ r ∈ range 3031, (wOf r : ℂ) *
        (conj (y i) * triB (om k) i j (triAt r) * y j) =
      3 * ∑ r ∈ range 3031, (wOf r : ℂ) *
        ∑ i ∈ range 683, ∑ j ∈ range 683, conj (y i) * triB (om k) i j (triAt r) * y j := by
    calc ∑ i ∈ range 683, ∑ j ∈ range 683, 3 * ∑ r ∈ range 3031, (wOf r : ℂ) *
          (conj (y i) * triB (om k) i j (triAt r) * y j)
        = 3 * ∑ i ∈ range 683, ∑ j ∈ range 683, ∑ r ∈ range 3031, (wOf r : ℂ) *
          (conj (y i) * triB (om k) i j (triAt r) * y j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = 3 * ∑ r ∈ range 3031, ∑ i ∈ range 683, ∑ j ∈ range 683, (wOf r : ℂ) *
          (conj (y i) * triB (om k) i j (triAt r) * y j) :=
          congrArg (fun s => 3 * s) ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm)
      _ = 3 * ∑ r ∈ range 3031, (wOf r : ℂ) *
          ∑ i ∈ range 683, ∑ j ∈ range 683, conj (y i) * triB (om k) i j (triAt r) * y j := by
          simp only [Finset.mul_sum]
  rw [hD, hT]

/-- The decomposition of the quadratic form into the twelve block forms. -/
theorem Qt_fourier (x : Nat → Nat → Int) :
    24 * (Qt x : ℂ) = ∑ k ∈ range 12, ∑ i ∈ range 683, ∑ j ∈ range 683,
      conj (xhat x k i) * Bk k i j * xhat x k j := by
  simp_rw [block_expand]
  rw [Finset.sum_add_distrib]
  have hd : ∑ k ∈ range 12, ∑ i ∈ range 683, 2 * (dOf i : ℂ) * (conj (xhat x k i) * xhat x k i) =
      24 * ∑ g ∈ range 12, ∑ i ∈ range 683, (dOf i : ℂ) * (x g i : ℂ) ^ 2 := by
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := range 12) (t := range 683)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.mul_sum, diag_fourier, ← Finset.mul_sum]
    ring
  have ht : ∑ k ∈ range 12, 3 * ∑ r ∈ range 3031, (wOf r : ℂ) *
        ∑ i ∈ range 683, ∑ j ∈ range 683, conj (xhat x k i) * triB (om k) i j (triAt r) * xhat x k j =
      24 * (3 * ∑ g ∈ range 12, ∑ r ∈ range 3031, (wOf r : ℂ) * (liftTerm x g (triAt r) : ℂ)) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_comm (s := range 12) (t := range 3031)]
    simp only [← Finset.mul_sum]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r hr
    rw [tri_fourier x (Finset.mem_range.1 hr)]
    ring
  rw [hd, ht]
  unfold Qt
  push_cast
  ring

/-- The quadratic form of Lemma 3 is nonnegative. -/
theorem Qt_nonneg (x : Nat → Nat → Int) : 0 ≤ Qt x := by
  have h := congrArg Complex.re (Qt_fourier x)
  rw [re_sum_range] at h
  have h2 : 0 ≤ ∑ k ∈ range 12, (∑ i ∈ range 683, ∑ j ∈ range 683,
      conj (xhat x k i) * Bk k i j * xhat x k j).re := by
    apply Finset.sum_nonneg; intro k hk
    exact Bk_psd (Finset.mem_range.1 hk) (xhat x k)
  have h3 : (24 * (Qt x : ℂ)).re = 24 * (Qt x : ℝ) := by
    rw [show (24 : ℂ) * (Qt x : ℂ) = ((24 * (Qt x : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [h3] at h
  have h4 : (0 : ℝ) ≤ Qt x := by linarith
  exact_mod_cast h4

end F271
