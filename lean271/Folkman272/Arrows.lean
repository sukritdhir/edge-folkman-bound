import Mathlib.Tactic.NormNum
import Folkman272.Graph
import Folkman272.Decomp

/-!
# Every 2-coloring of the edges of G272 has a monochromatic triangle

Let `c` be a coloring of the edges of G272 with two colors and suppose it has no monochromatic triangle.
Put `x g i = ±1` according to the color of the edge `g · e_i` (`g < 64`, `i < 129`).

* Each coordinate has `x g i ^ 2 = 1`, so the diagonal part of `Qt x` is `64 ∑ᵢ dOf i`.
* Each lifted triangle `g · t_r` (`g < 64`, `r < 574`) is a triangle of G272 (`triAtG`), and its three
  edges do not all have the same color, so the sum of the three pairwise products of its signs is `-1`.

Hence `Qt x = 64 (∑ᵢ dOf i - 3 ∑ᵣ wOf r) < 0` by the budget check, which contradicts `Qt_nonneg`.

The argument does not use that the pairs `(g, i)` run through every edge exactly once, or that the lifted
triangles are distinct: `Qt` is a sum over the index sets, and every term is computed from the edge
table and the triangle table, which the kernel checks.
-/

open Finset

namespace F272

open F288 (samePair third)

/-- The color of the pair `{u, v}` of numbers (`false` when one of them is not a vertex). -/
def col (c : Sym2 (Fin 272) → Bool) (u v : Nat) : Bool :=
  if h : u < 272 ∧ v < 272 then c s(⟨u, h.1⟩, ⟨v, h.2⟩) else false

theorem col_symm (c : Sym2 (Fin 272) → Bool) (u v : Nat) : col c u v = col c v u := by
  unfold col
  by_cases h : u < 272 ∧ v < 272
  · have h' : v < 272 ∧ u < 272 := ⟨h.2, h.1⟩
    rw [dite_eq_left h, dite_eq_left h', Sym2.eq_swap]
  · have h' : ¬(v < 272 ∧ u < 272) := fun h' => h ⟨h'.2, h'.1⟩
    rw [dite_eq_right h, dite_eq_right h']

theorem col_eq (c : Sym2 (Fin 272) → Bool) {u v : Nat} (hu : u < 272) (hv : v < 272) :
    col c u v = c s(⟨u, hu⟩, ⟨v, hv⟩) := by
  unfold col
  rw [dite_eq_left ⟨hu, hv⟩]

/-- The sign `±1` of a color. -/
def sgn (b : Bool) : Int := if b then 1 else -1

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> rfl

/-- Three signs that are not all equal: the sum of the pairwise products is `-1`. -/
theorem pairSum_sgn (p q r : Bool) (h : ¬(p = q ∧ p = r)) : pairSum (sgn p) (sgn q) (sgn r) = -1 := by
  cases p <;> cases q <;> cases r <;> simp_all [pairSum, sgn]

theorem samePair_col (c : Sym2 (Fin 272) → Bool) {p q a b : Nat} (h : samePair p q a b = true) :
    col c p q = col c a b := by
  unfold samePair at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact col_symm c _ _

/-- A triangle of G272 whose edges are not all of the same color contributes `-1`. -/
theorem tri_contrib (c : Sym2 (Fin 272) → Bool)
    (hc : ∀ a b d : Fin 272, G272.Adj a b → G272.Adj a d → G272.Adj b d →
      ¬(c s(a, b) = c s(a, d) ∧ c s(a, b) = c s(b, d)))
    {a b p q r s : Nat} (h : triOK a b p q r s = true) :
    pairSum (sgn (col c a b)) (sgn (col c p q)) (sgn (col c r s)) = -1 := by
  unfold triOK at h
  generalize third a b p q = d at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hab, had⟩, hbd⟩, hcase⟩ := h
  have ha := (adj_lt hab).1
  have hb := (adj_lt hab).2
  have hd := (adj_lt had).2
  have hno := hc ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hd⟩ hab had hbd
  rw [← col_eq c ha hb, ← col_eq c ha hd, ← col_eq c hb hd] at hno
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [samePair_col c h1, samePair_col c h2]
    exact pairSum_sgn _ _ _ hno
  · rw [samePair_col c h1, samePair_col c h2]
    have e : pairSum (sgn (col c a b)) (sgn (col c b d)) (sgn (col c a d)) =
        pairSum (sgn (col c a b)) (sgn (col c a d)) (sgn (col c b d)) := by
      unfold pairSum; ring
    rw [e]
    exact pairSum_sgn _ _ _ hno

/-- Condition (ii) of Lemma 3 for the averaged certificate: `∑ d < 3 ∑ w`. -/
theorem budget : ∑ i ∈ range 129, (dOf i : Int) < 3 * ∑ r ∈ range 574, (wOf r : Int) := by
  have h := budgetCheck_eq
  unfold budgetCheck at h
  rw [decide_eq_true_eq, sum_list_range, sum_list_range] at h
  exact_mod_cast h

/-- If all 64 blocks are positive semidefinite, every 2-coloring of the edges of G272 has a
monochromatic triangle. -/
theorem arrows_of_blocks (hB : ∀ a < 64, PSDBlock a) (c : Sym2 (Fin 272) → Bool) :
    ∃ a b d : Fin 272, G272.Adj a b ∧ G272.Adj a d ∧ G272.Adj b d ∧
      c s(a, b) = c s(a, d) ∧ c s(a, b) = c s(b, d) := by
  by_contra hne
  have hc : ∀ a b d : Fin 272, G272.Adj a b → G272.Adj a d → G272.Adj b d →
      ¬(c s(a, b) = c s(a, d) ∧ c s(a, b) = c s(b, d)) := by
    intro a b d h1 h2 h3 h4
    exact hne ⟨a, b, d, h1, h2, h3, h4⟩
  let x : Nat → Nat → Int := fun g i => sgn (col c (edgeU g i) (edgeW g i))
  have h1 : ∑ g ∈ range 64, ∑ i ∈ range 129, (dOf i : Int) * x g i ^ 2 =
      64 * ∑ i ∈ range 129, (dOf i : Int) := by
    have hx : ∀ g i, x g i ^ 2 = 1 := fun g i => sgn_sq _
    simp only [hx, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have h2 : ∑ g ∈ range 64, ((List.range 574).map fun r => (wOf r : Int) * liftTerm x g (triAt r)).sum =
      -(64 * ∑ r ∈ range 574, (wOf r : Int)) := by
    have hg : ∀ g ∈ range 64,
        ((List.range 574).map fun r => (wOf r : Int) * liftTerm x g (triAt r)).sum =
          -∑ r ∈ range 574, (wOf r : Int) := by
      intro g hg
      rw [list_sum_congr _ _ (fun r => -(wOf r : Int))]
      · rw [sum_list_range, Finset.sum_neg_distrib]
      · intro r hr
        have hl := lift_ok (Finset.mem_range.1 hg) (List.mem_range.1 hr)
        unfold liftOK at hl
        have e := tri_contrib c hc hl
        show (wOf r : Int) * pairSum (x (g ^^^ (triAt r).k1) (triAt r).i1)
          (x (g ^^^ (triAt r).k2) (triAt r).i2) (x (g ^^^ (triAt r).k3) (triAt r).i3) = -(wOf r : Int)
        rw [e]
        ring
    rw [Finset.sum_congr rfl hg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hQ : Qt x = 64 * (∑ i ∈ range 129, (dOf i : Int) - 3 * ∑ r ∈ range 574, (wOf r : Int)) := by
    unfold Qt
    rw [h1, h2]
    ring
  have h3 := Qt_nonneg hB x
  have hb := budget
  rw [hQ] at h3
  linarith

end F272
