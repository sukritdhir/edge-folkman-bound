import Folkman288.Fourier
import Folkman288.PSD
import Folkman288.Checks.Tri
import Folkman288.Checks.Cells

/-!
# The quadratic form and its block decomposition

`Qt x` is the quadratic form `37 ∑ x² + 8 ∑ (pairwise products over the lifted triangles)` in the
variables `x g i` (`g < 256`, `i < 36`).  Via the Fourier transform,
`256 · Qt x = ∑ₐ yₐᵀ B_a yₐ` with `yₐ = x̂(a, ·)` and `B_a` the 36 × 36 block matrices of `Defs.lean`.
-/

open Finset

namespace F288

/-! ## List helpers -/

theorem list_sum_finset_comm {α : Type*} (l : List α) (s : Finset Nat) (f : α → Nat → Int) :
    (l.map fun t => ∑ g ∈ s, f t g).sum = ∑ g ∈ s, (l.map fun t => f t g).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem list_sum_mul_left {α : Type*} (l : List α) (c : Int) (f : α → Int) :
    (l.map fun t => c * f t).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_add {α : Type*} (l : List α) (f g : α → Int) :
    (l.map fun t => f t + g t).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_congr {α : Type*} (l : List α) (f g : α → Int) (h : ∀ t ∈ l, f t = g t) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem list_sum_filter {α : Type*} (l : List α) (p : α → Bool) (f : α → Int) :
    ((l.filter p).map f).sum = (l.map fun c => if p c then f c else 0).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    by_cases hc : p c
    · simp [hc, ih]
    · simp [hc, ih]

theorem list_sum_flatMap {α β : Type*} (l : List α) (F : α → List β) (g : β → Int) :
    ((l.flatMap F).map g).sum = (l.map fun t => ((F t).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp [List.flatMap_cons, ih]

/-! ## Facts from the kernel checks -/

theorem triList_length : triList.length = 168 := by
  have := triCheck_eq
  simp only [triCheck, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

theorem tri_bounds {t : Tri} (ht : t ∈ triList) :
    t.k1 < 256 ∧ t.k2 < 256 ∧ t.k3 < 256 ∧ t.i1 < 36 ∧ t.i2 < 36 ∧ t.i3 < 36 := by
  have := triCheck_eq
  simp only [triCheck, Bool.and_eq_true] at this
  have h := List.all_eq_true.1 this.2 t ht
  simp only [triBounds, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem lift_ok {g : Nat} (hg : g < 256) {t : Tri} (ht : t ∈ triList) : liftOK g t = true :=
  List.all_eq_true.1 (triAtG_eq g hg) t ht

theorem cell_eq {i j : Nat} (hi : i < 36) (hj : j < 36) :
    cell i j = (contribs.filter fun c => c.1 == i && c.2.1 == j).map fun c => c.2.2 := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 cellsCheck_eq i (List.mem_range.2 hi)) j
    (List.mem_range.2 hj)
  rw [beq_iff_eq, List.filter_filter] at h
  have e : (fun c : Nat × Nat × Nat => c.2.1 == j && c.1 == i) = (fun c => c.1 == i && c.2.1 == j) := by
    funext c; exact Bool.and_comm _ _
  rw [h, e]

theorem contribs_bounds {c : Nat × Nat × Nat} (hc : c ∈ contribs) : c.1 < 36 ∧ c.2.1 < 36 := by
  unfold contribs at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨t, ht, hc⟩ := hc
  obtain ⟨-, -, -, h1, h2, h3⟩ := tri_bounds ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩

/-! ## The quadratic form -/

def pairSum (x1 x2 x3 : Int) : Int := x1 * x2 + x1 * x3 + x2 * x3

/-- The quadratic form on the lifted coordinates. -/
def Qt (x : Nat → Nat → Int) : Int :=
  37 * ∑ g ∈ range 256, ∑ i ∈ range 36, x g i ^ 2 +
    8 * ∑ g ∈ range 256, (triList.map fun t =>
      pairSum (x (g ^^^ t.k1) t.i1) (x (g ^^^ t.k2) t.i2) (x (g ^^^ t.k3) t.i3)).sum

/-- The quadratic form of the block of the character `a`. -/
def Fa (a : Nat) (y : Nat → Int) : Int :=
  37 * ∑ i ∈ range 36, y i ^ 2 +
    8 * (triList.map fun t =>
      chi a (t.k1 ^^^ t.k2) * y t.i1 * y t.i2 + chi a (t.k1 ^^^ t.k3) * y t.i1 * y t.i3 +
        chi a (t.k2 ^^^ t.k3) * y t.i2 * y t.i3).sum

theorem shift_sum (x : Nat → Nat → Int) (i j : Nat) {k1 k2 : Nat} (h1 : k1 < 256) :
    ∑ g ∈ range 256, x (g ^^^ k1) i * x (g ^^^ k2) j =
      ∑ g ∈ range 256, x g i * x (g ^^^ (k1 ^^^ k2)) j := by
  rw [← sum_xor (fun g => x (g ^^^ k1) i * x (g ^^^ k2) j) h1]
  apply Finset.sum_congr rfl; intro g _
  simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem pair_fourier (x : Nat → Nat → Int) (i j : Nat) {k1 k2 : Nat} (h1 : k1 < 256) (h2 : k2 < 256) :
    256 * ∑ g ∈ range 256, x (g ^^^ k1) i * x (g ^^^ k2) j =
      ∑ a ∈ range 256, chi a (k1 ^^^ k2) * xhat x a i * xhat x a j := by
  rw [shift_sum x i j h1, parseval x i j (xor_lt256 h1 h2)]

theorem Qt_fourier (x : Nat → Nat → Int) :
    256 * Qt x = ∑ a ∈ range 256, Fa a (xhat x a) := by
  -- the diagonal part
  have hd : 256 * ∑ g ∈ range 256, ∑ i ∈ range 36, x g i ^ 2 =
      ∑ a ∈ range 256, ∑ i ∈ range 36, xhat x a i ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    have := parseval x i i (k := 0) (by norm_num)
    simp only [chi_zero, one_mul, Nat.xor_zero] at this
    simp only [sq]
    exact this.symm
  -- the triangle part
  have ht : 256 * ∑ g ∈ range 256, (triList.map fun t =>
      pairSum (x (g ^^^ t.k1) t.i1) (x (g ^^^ t.k2) t.i2) (x (g ^^^ t.k3) t.i3)).sum =
      ∑ a ∈ range 256, (triList.map fun t =>
        chi a (t.k1 ^^^ t.k2) * xhat x a t.i1 * xhat x a t.i2 +
          chi a (t.k1 ^^^ t.k3) * xhat x a t.i1 * xhat x a t.i3 +
          chi a (t.k2 ^^^ t.k3) * xhat x a t.i2 * xhat x a t.i3).sum := by
    rw [← list_sum_finset_comm, ← list_sum_finset_comm, ← list_sum_mul_left]
    apply list_sum_congr; intro t htl
    obtain ⟨hk1, hk2, hk3, -, -, -⟩ := tri_bounds htl
    unfold pairSum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      mul_add, mul_add, pair_fourier x _ _ hk1 hk2, pair_fourier x _ _ hk1 hk3,
      pair_fourier x _ _ hk2 hk3]
  unfold Qt Fa
  rw [mul_add, ← mul_assoc, mul_comm (256 : Int) 37, mul_assoc, hd, ← mul_assoc, mul_comm (256 : Int) 8,
    mul_assoc, ht, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The block form `Fa` is the quadratic form of the matrix `Bent a`. -/
theorem Fa_eq (a : Nat) (y : Nat → Int) :
    Fa a y = ∑ i ∈ range 36, ∑ j ∈ range 36, y i * Bent a i j * y j := by
  -- the entries of `Bent a` as list sums over the contributions
  have hS : ∀ i < 36, ∀ j < 36, ((cell i j).map (chi a)).sum =
      (contribs.map fun c => if c.1 = i ∧ c.2.1 = j then chi a c.2.2 else 0).sum := by
    intro i hi j hj
    rw [cell_eq hi hj, List.map_map, list_sum_filter]
    apply list_sum_congr; intro c _
    by_cases h : c.1 = i ∧ c.2.1 = j
    · simp [h]
    · have h' : ¬((c.1 == i && c.2.1 == j) = true) := by simpa using h
      simp [h, h']
  have hind : ∀ c ∈ contribs, ∀ v : Int,
      ∑ i ∈ range 36, ∑ j ∈ range 36, (if c.1 = i ∧ c.2.1 = j then v else 0) = v := by
    intro c hc v
    obtain ⟨h1, h2⟩ := contribs_bounds hc
    rw [Finset.sum_eq_single c.1]
    · rw [Finset.sum_eq_single c.2.1]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_range.2 h2) h
    · intro i _ hi
      apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_range.2 h1) h
  -- the right-hand side
  have e1 : ∑ i ∈ range 36, ∑ j ∈ range 36, y i * Bent a i j * y j =
      37 * ∑ i ∈ range 36, y i ^ 2 +
        4 * (contribs.map fun c => chi a c.2.2 * y c.1 * y c.2.1).sum := by
    have e2 : ∀ i ∈ range 36, ∑ j ∈ range 36, y i * Bent a i j * y j =
        37 * y i ^ 2 + 4 * ∑ j ∈ range 36,
          (contribs.map fun c => if c.1 = i ∧ c.2.1 = j then chi a c.2.2 * y c.1 * y c.2.1 else 0).sum := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have e3 : ∀ j ∈ range 36, y i * Bent a i j * y j =
          (if i = j then 37 * y i ^ 2 else 0) +
            4 * (contribs.map fun c => if c.1 = i ∧ c.2.1 = j then chi a c.2.2 * y c.1 * y c.2.1 else 0).sum := by
        intro j hj
        unfold Bent
        rw [hS i hi' j (Finset.mem_range.1 hj)]
        have e4 : (contribs.map fun c => if c.1 = i ∧ c.2.1 = j then chi a c.2.2 * y c.1 * y c.2.1 else 0) =
            contribs.map fun c => y i * y j * (if c.1 = i ∧ c.2.1 = j then chi a c.2.2 else 0) := by
          apply List.map_congr_left; intro c _
          by_cases h : c.1 = i ∧ c.2.1 = j
          · rw [ite_eq_left h, ite_eq_left h, h.1, h.2]; ring
          · rw [ite_eq_right h, ite_eq_right h, mul_zero]
        rw [e4, list_sum_mul_left]
        split_ifs with hij
        · subst hij; ring
        · ring
      rw [Finset.sum_congr rfl e3, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hi, ← Finset.mul_sum]
    have e6 : ∑ i ∈ range 36, ∑ j ∈ range 36, (contribs.map fun c =>
          if c.1 = i ∧ c.2.1 = j then chi a c.2.2 * y c.1 * y c.2.1 else 0).sum =
        (contribs.map fun c => chi a c.2.2 * y c.1 * y c.2.1).sum := by
      have e5 : ∀ i ∈ range 36, ∑ j ∈ range 36, (contribs.map fun c =>
          if c.1 = i ∧ c.2.1 = j then chi a c.2.2 * y c.1 * y c.2.1 else 0).sum =
          (contribs.map fun c => ∑ j ∈ range 36,
            if c.1 = i ∧ c.2.1 = j then chi a c.2.2 * y c.1 * y c.2.1 else 0).sum := by
        intro i _; rw [list_sum_finset_comm]
      rw [Finset.sum_congr rfl e5, ← list_sum_finset_comm]
      apply list_sum_congr; intro c hc
      exact hind c hc _
    rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e6]
  have e7 : 4 * (contribs.map fun c => chi a c.2.2 * y c.1 * y c.2.1).sum =
      8 * (triList.map fun t =>
        chi a (t.k1 ^^^ t.k2) * y t.i1 * y t.i2 + chi a (t.k1 ^^^ t.k3) * y t.i1 * y t.i3 +
          chi a (t.k2 ^^^ t.k3) * y t.i2 * y t.i3).sum := by
    unfold contribs
    rw [list_sum_flatMap, ← list_sum_mul_left, ← list_sum_mul_left]
    apply list_sum_congr; intro t _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  rw [e1, e7]
  rfl

theorem Qt_nonneg (hB : ∀ a < 256, PSDBlock a) (x : Nat → Nat → Int) : 0 ≤ Qt x := by
  have h := Qt_fourier x
  have h2 : 0 ≤ ∑ a ∈ range 256, Fa a (xhat x a) := by
    apply Finset.sum_nonneg; intro a ha
    rw [Fa_eq]
    exact hB a (Finset.mem_range.1 ha) _
  linarith

end F288
