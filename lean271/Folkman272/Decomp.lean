import Folkman272.Fourier
import Folkman272.PSD
import Folkman272.Checks.Tri
import Folkman272.Checks.Cells

/-!
# The quadratic form of Lemma 3 and its block decomposition

`Qt x = ∑ d · x² + 3 ∑ w · (pairwise products over the lifted triangles)` in the variables `x g i`
(`g < 64`, `i < 129`), where the edge orbit `i` has the number `dOf i` and the triangle orbit `r` the
weight `wOf r`.  Via the Fourier transform, `64 · Qt x = ∑ₐ Fa a (x̂(a, ·))` and
`2 · Fa a y = yᵀ B_a y` with the 129 × 129 blocks `B_a = Bent a` of `Defs.lean`.
-/

open Finset

namespace F272

open F288 (chi chi_zero Tri)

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

theorem tri_bounds {r : Nat} (hr : r < 574) :
    (triAt r).k1 < 64 ∧ (triAt r).k2 < 64 ∧ (triAt r).k3 < 64 ∧
      (triAt r).i1 < 129 ∧ (triAt r).i2 < 129 ∧ (triAt r).i3 < 129 := by
  have h := List.all_eq_true.1 triCheck_eq r (List.mem_range.2 hr)
  simp only [triBounds, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem lift_ok {g : Nat} (hg : g < 64) {r : Nat} (hr : r < 574) : liftOK g (triAt r) = true :=
  List.all_eq_true.1 (triAtG_eq g hg) r (List.mem_range.2 hr)

theorem cell_eq {i j : Nat} (hi : i < 129) (hj : j < 129) :
    cell i j = (contribs.filter fun c => c.1 == i && c.2.1 == j).map fun c => (c.2.2.1, c.2.2.2) := by
  have h := List.all_eq_true.1 (cellsRow_eq i hi) j (List.mem_range.2 hj)
  rw [beq_iff_eq, List.filter_filter] at h
  have e : (fun c : Nat × Nat × Nat × Nat => c.2.1 == j && c.1 == i) =
      (fun c => c.1 == i && c.2.1 == j) := by
    funext c; exact Bool.and_comm _ _
  rw [h, e]

theorem contribs_bounds {c : Nat × Nat × Nat × Nat} (hc : c ∈ contribs) : c.1 < 129 ∧ c.2.1 < 129 := by
  unfold contribs at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨r, hr, hc⟩ := hc
  obtain ⟨-, -, -, h1, h2, h3⟩ := tri_bounds (List.mem_range.1 hr)
  simp only [tri6, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩

/-! ## The quadratic form -/

def pairSum (x1 x2 x3 : Int) : Int := x1 * x2 + x1 * x3 + x2 * x3

/-- The sum of the pairwise products of the coordinates of the lifted triangle `g · t`. -/
def liftTerm (x : Nat → Nat → Int) (g : Nat) (t : Tri) : Int :=
  pairSum (x (g ^^^ t.k1) t.i1) (x (g ^^^ t.k2) t.i2) (x (g ^^^ t.k3) t.i3)

/-- The block version of `liftTerm` for the character `a`. -/
def triTerm (a : Nat) (y : Nat → Int) (t : Tri) : Int :=
  chi a (t.k1 ^^^ t.k2) * y t.i1 * y t.i2 + chi a (t.k1 ^^^ t.k3) * y t.i1 * y t.i3 +
    chi a (t.k2 ^^^ t.k3) * y t.i2 * y t.i3

/-- The quadratic form of Lemma 3 on the lifted coordinates. -/
def Qt (x : Nat → Nat → Int) : Int :=
  ∑ g ∈ range 64, ∑ i ∈ range 129, (dOf i : Int) * x g i ^ 2 +
    3 * ∑ g ∈ range 64, ((List.range 574).map fun r => (wOf r : Int) * liftTerm x g (triAt r)).sum

/-- The quadratic form of the block of the character `a`. -/
def Fa (a : Nat) (y : Nat → Int) : Int :=
  ∑ i ∈ range 129, (dOf i : Int) * y i ^ 2 +
    3 * ((List.range 574).map fun r => (wOf r : Int) * triTerm a y (triAt r)).sum

theorem shift_sum (x : Nat → Nat → Int) (i j : Nat) {k1 k2 : Nat} (h1 : k1 < 64) :
    ∑ g ∈ range 64, x (g ^^^ k1) i * x (g ^^^ k2) j =
      ∑ g ∈ range 64, x g i * x (g ^^^ (k1 ^^^ k2)) j := by
  rw [← sum_xor (fun g => x (g ^^^ k1) i * x (g ^^^ k2) j) h1]
  apply Finset.sum_congr rfl; intro g _
  simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem pair_fourier (x : Nat → Nat → Int) (i j : Nat) {k1 k2 : Nat} (h1 : k1 < 64) (h2 : k2 < 64) :
    64 * ∑ g ∈ range 64, x (g ^^^ k1) i * x (g ^^^ k2) j =
      ∑ a ∈ range 64, chi a (k1 ^^^ k2) * xhat x a i * xhat x a j := by
  rw [shift_sum x i j h1, parseval x i j (xor_lt64 h1 h2)]

theorem lift_fourier (x : Nat → Nat → Int) {r : Nat} (hr : r < 574) :
    64 * ∑ g ∈ range 64, liftTerm x g (triAt r) = ∑ a ∈ range 64, triTerm a (xhat x a) (triAt r) := by
  obtain ⟨hk1, hk2, hk3, -, -, -⟩ := tri_bounds hr
  unfold liftTerm triTerm pairSum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    mul_add, mul_add, pair_fourier x _ _ hk1 hk2, pair_fourier x _ _ hk1 hk3, pair_fourier x _ _ hk2 hk3]

theorem Qt_fourier (x : Nat → Nat → Int) :
    64 * Qt x = ∑ a ∈ range 64, Fa a (xhat x a) := by
  -- the diagonal part
  have hd : 64 * ∑ g ∈ range 64, ∑ i ∈ range 129, (dOf i : Int) * x g i ^ 2 =
      ∑ a ∈ range 64, ∑ i ∈ range 129, (dOf i : Int) * xhat x a i ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    have := parseval x i i (k := 0) (by norm_num)
    simp only [chi_zero, one_mul, Nat.xor_zero] at this
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp only [sq]
    rw [this]; ring
  -- the triangle part
  have ht : 64 * ∑ g ∈ range 64, ((List.range 574).map fun r => (wOf r : Int) * liftTerm x g (triAt r)).sum =
      ∑ a ∈ range 64, ((List.range 574).map fun r => (wOf r : Int) * triTerm a (xhat x a) (triAt r)).sum := by
    rw [← list_sum_finset_comm, ← list_sum_finset_comm, ← list_sum_mul_left]
    apply list_sum_congr; intro r hr
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← lift_fourier x (List.mem_range.1 hr)]
    ring
  unfold Qt Fa
  rw [mul_add, hd, ← mul_assoc, mul_comm (64 : Int) 3, mul_assoc, ht, Finset.mul_sum,
    ← Finset.sum_add_distrib]

/-- The block form `Fa` is half the quadratic form of the matrix `Bent a`. -/
theorem Fa_eq (a : Nat) (y : Nat → Int) :
    2 * Fa a y = ∑ i ∈ range 129, ∑ j ∈ range 129, y i * Bent a i j * y j := by
  -- the entries of `Bent a` as list sums over the contributions
  have hS : ∀ i < 129, ∀ j < 129, ((cell i j).map fun kw => (kw.2 : Int) * chi a kw.1).sum =
      (contribs.map fun c => if c.1 = i ∧ c.2.1 = j then (c.2.2.2 : Int) * chi a c.2.2.1 else 0).sum := by
    intro i hi j hj
    rw [cell_eq hi hj, List.map_map, list_sum_filter]
    apply list_sum_congr; intro c _
    by_cases h : c.1 = i ∧ c.2.1 = j
    · simp [h]
    · have h' : ¬((c.1 == i && c.2.1 == j) = true) := by simpa using h
      simp [h, h']
  have hind : ∀ c ∈ contribs, ∀ v : Int,
      ∑ i ∈ range 129, ∑ j ∈ range 129, (if c.1 = i ∧ c.2.1 = j then v else 0) = v := by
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
  have e1 : ∑ i ∈ range 129, ∑ j ∈ range 129, y i * Bent a i j * y j =
      2 * ∑ i ∈ range 129, (dOf i : Int) * y i ^ 2 +
        3 * (contribs.map fun c => (c.2.2.2 : Int) * chi a c.2.2.1 * y c.1 * y c.2.1).sum := by
    have e2 : ∀ i ∈ range 129, ∑ j ∈ range 129, y i * Bent a i j * y j =
        2 * ((dOf i : Int) * y i ^ 2) + 3 * ∑ j ∈ range 129,
          (contribs.map fun c => if c.1 = i ∧ c.2.1 = j then
            (c.2.2.2 : Int) * chi a c.2.2.1 * y c.1 * y c.2.1 else 0).sum := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have e3 : ∀ j ∈ range 129, y i * Bent a i j * y j =
          (if i = j then 2 * ((dOf i : Int) * y i ^ 2) else 0) +
            3 * (contribs.map fun c => if c.1 = i ∧ c.2.1 = j then
              (c.2.2.2 : Int) * chi a c.2.2.1 * y c.1 * y c.2.1 else 0).sum := by
        intro j hj
        unfold Bent
        rw [hS i hi' j (Finset.mem_range.1 hj)]
        have e4 : (contribs.map fun c => if c.1 = i ∧ c.2.1 = j then
              (c.2.2.2 : Int) * chi a c.2.2.1 * y c.1 * y c.2.1 else 0) =
            contribs.map fun c => y i * y j *
              (if c.1 = i ∧ c.2.1 = j then (c.2.2.2 : Int) * chi a c.2.2.1 else 0) := by
          apply List.map_congr_left; intro c _
          by_cases h : c.1 = i ∧ c.2.1 = j
          · rw [ite_eq_left h, ite_eq_left h, h.1, h.2]; ring
          · rw [ite_eq_right h, ite_eq_right h, mul_zero]
        rw [e4, list_sum_mul_left]
        split_ifs with hij
        · subst hij; ring
        · ring
      rw [Finset.sum_congr rfl e3, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hi,
        ← Finset.mul_sum]
    have e6 : ∑ i ∈ range 129, ∑ j ∈ range 129, (contribs.map fun c =>
          if c.1 = i ∧ c.2.1 = j then (c.2.2.2 : Int) * chi a c.2.2.1 * y c.1 * y c.2.1 else 0).sum =
        (contribs.map fun c => (c.2.2.2 : Int) * chi a c.2.2.1 * y c.1 * y c.2.1).sum := by
      have e5 : ∀ i ∈ range 129, ∑ j ∈ range 129, (contribs.map fun c =>
          if c.1 = i ∧ c.2.1 = j then (c.2.2.2 : Int) * chi a c.2.2.1 * y c.1 * y c.2.1 else 0).sum =
          (contribs.map fun c => ∑ j ∈ range 129,
            if c.1 = i ∧ c.2.1 = j then (c.2.2.2 : Int) * chi a c.2.2.1 * y c.1 * y c.2.1 else 0).sum := by
        intro i _; rw [list_sum_finset_comm]
      rw [Finset.sum_congr rfl e5, ← list_sum_finset_comm]
      apply list_sum_congr; intro c hc
      exact hind c hc _
    rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e6]
  have e7 : (contribs.map fun c => (c.2.2.2 : Int) * chi a c.2.2.1 * y c.1 * y c.2.1).sum =
      2 * ((List.range 574).map fun r => (wOf r : Int) * triTerm a y (triAt r)).sum := by
    unfold contribs
    rw [list_sum_flatMap, ← list_sum_mul_left]
    apply list_sum_congr; intro r _
    simp only [tri6, triTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  rw [e1, e7]
  unfold Fa
  ring

theorem Qt_nonneg (hB : ∀ a < 64, PSDBlock a) (x : Nat → Nat → Int) : 0 ≤ Qt x := by
  have h := Qt_fourier x
  have h2 : 0 ≤ ∑ a ∈ range 64, Fa a (xhat x a) := by
    apply Finset.sum_nonneg; intro a ha
    have := hB a (Finset.mem_range.1 ha) (xhat x a)
    rw [← Fa_eq] at this
    linarith
  linarith

end F272
