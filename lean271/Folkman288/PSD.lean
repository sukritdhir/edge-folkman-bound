import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Folkman288.Defs

/-!
# Positive semidefiniteness from a rounded Cholesky factor

`blockOK a c = true` (checked by the kernel for every `a < 256`) says: with `L = Lof c`, the matrix
`R = s² B_a - L Lᵀ` is diagonally dominant in the sense `∑ⱼ |R i j| + ∑ⱼ |R j i| ≤ 4 R i i`.  Then
`s² yᵀ B_a y = yᵀ R y + ∑ₖ (∑ᵢ yᵢ Lᵢₖ)² ≥ 0`.
-/

open Finset

namespace F288

/-- A list sum as a sum over the positions of the list. -/
theorem list_sum_eq_range {α : Type*} (l : List α) (f : α → Int) (d : α) :
    (l.map f).sum = ∑ k ∈ range l.length, f (l.getD k d) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem dot_eq (l1 l2 : List Int) :
    dot l1 l2 = ∑ k ∈ range l1.length, l1.getD k 0 * l2.getD k 0 := by
  induction l1 generalizing l2 with
  | nil => simp [dot]
  | cons x xs ih =>
    cases l2 with
    | nil => simp [dot]
    | cons y ys =>
      rw [dot, ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

theorem dot_eq_range (l1 l2 : List Int) (M : Nat) (hM : l1.length ≤ M) :
    dot l1 l2 = ∑ k ∈ range M, l1.getD k 0 * l2.getD k 0 := by
  rw [dot_eq]
  apply Finset.sum_subset (Finset.range_subset_range.2 hM)
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  rw [List.getD_eq_default _ _ hk, zero_mul]

theorem length_mapI {α β : Type} (f : Nat → α → β) (n : Nat) (l : List α) :
    (mapI f n l).length = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => simp [mapI, ih]

theorem getD_mapI {α β : Type} (f : Nat → α → β) (l : List α) (da : α) (db : β) :
    ∀ (n i : Nat), i < l.length → (mapI f n l).getD i db = f (n + i) (l.getD i da) := by
  induction l with
  | nil => intro n i hi; simp at hi
  | cons a l ih =>
    intro n i hi
    cases i with
    | zero => simp [mapI]
    | succ i =>
      simp only [mapI, List.getD_cons_succ]
      rw [ih (n + 1) i (by simpa using hi)]
      congr 1; omega

/-- Diagonal dominance (in the row-plus-column form) implies positive semidefiniteness. -/
theorem dd_psd (n : Nat) (R : Nat → Nat → Int)
    (h : ∀ i < n, (∑ j ∈ range n, |R i j|) + (∑ j ∈ range n, |R j i|) ≤ 4 * R i i)
    (y : Nat → Int) : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, y i * R i j * y j := by
  -- termwise inequality
  have key : ∀ i j, 0 ≤ 2 * (y i * R i j * y j) + |R i j| * (y i ^ 2 + y j ^ 2) -
      (if i = j then (2 * R i i + 2 * |R i i|) * y i ^ 2 else 0) := by
    intro i j
    split_ifs with hij
    · subst hij; ring_nf; exact le_refl _
    · rcases abs_cases (R i j) with ⟨hR, _⟩ | ⟨hR, hneg⟩
      · rw [hR]; nlinarith [sq_nonneg (y i + y j), sq_nonneg (y i - y j)]
      · rw [hR]; nlinarith [sq_nonneg (y i + y j), sq_nonneg (y i - y j)]
  have hsum : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, (2 * (y i * R i j * y j) + |R i j| * (y i ^ 2 + y j ^ 2) -
      (if i = j then (2 * R i i + 2 * |R i i|) * y i ^ 2 else 0)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => key i j
  have e1 : ∑ i ∈ range n, ∑ j ∈ range n, (2 * (y i * R i j * y j) + |R i j| * (y i ^ 2 + y j ^ 2) -
      (if i = j then (2 * R i i + 2 * |R i i|) * y i ^ 2 else 0)) =
      2 * (∑ i ∈ range n, ∑ j ∈ range n, y i * R i j * y j) +
      (∑ i ∈ range n, y i ^ 2 * ((∑ j ∈ range n, |R i j|) + (∑ j ∈ range n, |R j i|))) -
      ∑ i ∈ range n, (2 * R i i + 2 * |R i i|) * y i ^ 2 := by
    have a1 : ∀ i ∈ range n, ∑ j ∈ range n, (2 * (y i * R i j * y j) + |R i j| * (y i ^ 2 + y j ^ 2) -
        (if i = j then (2 * R i i + 2 * |R i i|) * y i ^ 2 else 0)) =
        2 * (∑ j ∈ range n, y i * R i j * y j) + y i ^ 2 * (∑ j ∈ range n, |R i j|) +
        (∑ j ∈ range n, |R i j| * y j ^ 2) - (2 * R i i + 2 * |R i i|) * y i ^ 2 := by
      intro i hi
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left hi]
      have : ∑ j ∈ range n, (2 * (y i * R i j * y j) + |R i j| * (y i ^ 2 + y j ^ 2)) =
          2 * (∑ j ∈ range n, y i * R i j * y j) + y i ^ 2 * (∑ j ∈ range n, |R i j|) +
          ∑ j ∈ range n, |R i j| * y j ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [this]
    rw [Finset.sum_congr rfl a1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have a2 : ∑ i ∈ range n, ∑ j ∈ range n, |R i j| * y j ^ 2 =
        ∑ i ∈ range n, y i ^ 2 * ∑ j ∈ range n, |R j i| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [a2]
    have a3 : ∑ i ∈ range n, y i ^ 2 * ((∑ j ∈ range n, |R i j|) + (∑ j ∈ range n, |R j i|)) =
        (∑ i ∈ range n, y i ^ 2 * ∑ j ∈ range n, |R i j|) +
        ∑ i ∈ range n, y i ^ 2 * ∑ j ∈ range n, |R j i| := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    rw [a3]; ring
  have hdiag : 0 ≤ ∑ i ∈ range n, (2 * R i i + 2 * |R i i|) * y i ^ 2 -
      ∑ i ∈ range n, y i ^ 2 * ((∑ j ∈ range n, |R i j|) + (∑ j ∈ range n, |R j i|)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg; intro i hi
    have hi' := h i (Finset.mem_range.1 hi)
    have : R i i ≤ |R i i| := le_abs_self _
    have hy : 0 ≤ y i ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-- The statement that the block matrix of the character `a` is positive semidefinite. -/
def PSDBlock (a : Nat) : Prop :=
  ∀ y : Nat → Int, 0 ≤ ∑ i ∈ range 36, ∑ j ∈ range 36, y i * Bent a i j * y j

theorem psd_of_blockOK (a c : Nat) (h : blockOK a c = true) : PSDBlock a := by
  intro y
  set L := Lof c with hL
  unfold blockOK at h
  rw [← hL] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlen, hrows⟩, hdd⟩ := h
  have hrow : ∀ i, (L.getD i []).length ≤ 36 := by
    intro i
    by_cases hi : i < L.length
    · rw [List.getD_eq_getElem _ _ hi]
      have := List.all_eq_true.1 hrows _ (List.getElem_mem hi)
      simpa using this
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  -- the remainder matrix
  let R : Nat → Nat → Int := fun i j => s2 * Bent a i j - dot (L.getD i []) (L.getD j [])
  have hRrow : ∀ i < 36, (Rmat a L).getD i [] = mapI (fun j Lj => s2 * Bent a i j - dot (L.getD i []) Lj) 0 L := by
    intro i hi
    unfold Rmat
    rw [getD_mapI _ _ [] [] 0 i (by omega)]
    simp
  have hRent : ∀ i < 36, ∀ j < 36, ((Rmat a L).getD i []).getD j 0 = R i j := by
    intro i hi j hj
    rw [hRrow i hi, getD_mapI _ _ [] 0 0 j (by omega)]
    simp [R]
  have hRlen : ∀ i < 36, ((Rmat a L).getD i []).length = 36 := by
    intro i hi; rw [hRrow i hi, length_mapI, hlen]
  have hRmlen : (Rmat a L).length = 36 := by unfold Rmat; rw [length_mapI, hlen]
  have hdd' : ∀ i < 36, (∑ j ∈ range 36, |R i j|) + (∑ j ∈ range 36, |R j i|) ≤ 4 * R i i := by
    intro i hi
    have := List.all_eq_true.1 hdd i (List.mem_range.2 hi)
    simp only [decide_eq_true_eq] at this
    have e1 : absSum ((Rmat a L).getD i []) = ∑ j ∈ range 36, |R i j| := by
      unfold absSum
      rw [list_sum_eq_range _ _ 0, hRlen i hi]
      apply Finset.sum_congr rfl; intro j hj
      rw [hRent i hi j (Finset.mem_range.1 hj)]; simp
    have e2 : colAbs (Rmat a L) i = ∑ j ∈ range 36, |R j i| := by
      unfold colAbs
      rw [list_sum_eq_range _ _ [], hRmlen]
      apply Finset.sum_congr rfl; intro j hj
      rw [hRent j (Finset.mem_range.1 hj) i hi]; simp
    rw [e1, e2, hRent i hi i hi] at this
    exact this
  have h1 := dd_psd 36 R hdd' y
  -- the Gram part
  have h2 : ∑ i ∈ range 36, ∑ j ∈ range 36, y i * dot (L.getD i []) (L.getD j []) * y j =
      ∑ k ∈ range 36, (∑ i ∈ range 36, y i * (L.getD i []).getD k 0) ^ 2 := by
    have hd : ∀ i j, dot (L.getD i []) (L.getD j []) =
        ∑ k ∈ range 36, (L.getD i []).getD k 0 * (L.getD j []).getD k 0 :=
      fun i j => dot_eq_range _ _ 36 (hrow i)
    calc ∑ i ∈ range 36, ∑ j ∈ range 36, y i * dot (L.getD i []) (L.getD j []) * y j
        = ∑ i ∈ range 36, ∑ j ∈ range 36, ∑ k ∈ range 36,
            (y i * (L.getD i []).getD k 0) * (y j * (L.getD j []).getD k 0) := by
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          rw [hd, Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ i ∈ range 36, ∑ k ∈ range 36, ∑ j ∈ range 36,
            (y i * (L.getD i []).getD k 0) * (y j * (L.getD j []).getD k 0) := by
          apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = ∑ k ∈ range 36, ∑ i ∈ range 36, ∑ j ∈ range 36,
            (y i * (L.getD i []).getD k 0) * (y j * (L.getD j []).getD k 0) := Finset.sum_comm
      _ = ∑ k ∈ range 36, (∑ i ∈ range 36, y i * (L.getD i []).getD k 0) ^ 2 := by
          apply Finset.sum_congr rfl; intro k _; rw [sq, Finset.sum_mul_sum]
  have h3 : 0 ≤ ∑ k ∈ range 36, (∑ i ∈ range 36, y i * (L.getD i []).getD k 0) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have h4 : s2 * ∑ i ∈ range 36, ∑ j ∈ range 36, y i * Bent a i j * y j =
      (∑ i ∈ range 36, ∑ j ∈ range 36, y i * R i j * y j) +
      ∑ i ∈ range 36, ∑ j ∈ range 36, y i * dot (L.getD i []) (L.getD j []) * y j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    simp only [R]; ring
  have hs2 : (0 : Int) < s2 := by unfold s2; norm_num
  have h5 : 0 ≤ s2 * ∑ i ∈ range 36, ∑ j ∈ range 36, y i * Bent a i j * y j := by
    rw [h4]; rw [h2]; linarith
  by_contra hneg
  push Not at hneg
  have : s2 * ∑ i ∈ range 36, ∑ j ∈ range 36, y i * Bent a i j * y j < 0 := mul_neg_of_pos_of_neg hs2 hneg
  linarith

end F288
