import Mathlib.Tactic.NormNum
import Folkman288.Graph
import Folkman288.Decomp

/-!
# Every 2-coloring of the edges of G288 has a monochromatic triangle

Let `c` be a coloring of the edges of G288 with two colors and suppose it has no monochromatic triangle.
Put `x g i = ±1` according to the color of the edge `g · e_i` (`g < 256`, `i < 36`).

* Each of the `256 · 36 = 9216` coordinates has `x g i ^ 2 = 1`.
* Each of the `256 · 168 = 43008` lifted triangles `g · t` is a triangle of G288 (`triCheck`), and its three
  edges do not all have the same color, so the sum of the three pairwise products of its signs is `-1`.

Hence `Qt x = 37 · 9216 - 8 · 43008 = -3072 < 0`, which contradicts `Qt_nonneg`.

The argument does not use that the pairs `(g, i)` run through every edge exactly once, or that the lifted
triangles are distinct: `Qt` is a sum over the index sets, and every term is computed from the edge
table and the triangle table, which the kernel checks.
-/

open Finset

namespace F288

/-- The color of the pair `{u, v}` of numbers (`false` when one of them is not a vertex). -/
def col (c : Sym2 (Fin 288) → Bool) (u v : Nat) : Bool :=
  if h : u < 288 ∧ v < 288 then c s(⟨u, h.1⟩, ⟨v, h.2⟩) else false

theorem col_symm (c : Sym2 (Fin 288) → Bool) (u v : Nat) : col c u v = col c v u := by
  unfold col
  by_cases h : u < 288 ∧ v < 288
  · have h' : v < 288 ∧ u < 288 := ⟨h.2, h.1⟩
    rw [dite_eq_left h, dite_eq_left h', Sym2.eq_swap]
  · have h' : ¬(v < 288 ∧ u < 288) := fun h' => h ⟨h'.2, h'.1⟩
    rw [dite_eq_right h, dite_eq_right h']

theorem col_eq (c : Sym2 (Fin 288) → Bool) {u v : Nat} (hu : u < 288) (hv : v < 288) :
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

theorem samePair_col (c : Sym2 (Fin 288) → Bool) {p q a b : Nat} (h : samePair p q a b = true) :
    col c p q = col c a b := by
  unfold samePair at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact col_symm c _ _

/-- A triangle of G288 whose edges are not all of the same color contributes `-1`. -/
theorem tri_contrib (c : Sym2 (Fin 288) → Bool)
    (hc : ∀ a b d : Fin 288, G288.Adj a b → G288.Adj a d → G288.Adj b d →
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

/-- If all 256 blocks are positive semidefinite, every 2-coloring of the edges of G288 has a
monochromatic triangle. -/
theorem arrows_of_blocks (hB : ∀ a < 256, PSDBlock a) (c : Sym2 (Fin 288) → Bool) :
    ∃ a b d : Fin 288, G288.Adj a b ∧ G288.Adj a d ∧ G288.Adj b d ∧
      c s(a, b) = c s(a, d) ∧ c s(a, b) = c s(b, d) := by
  by_contra hne
  have hc : ∀ a b d : Fin 288, G288.Adj a b → G288.Adj a d → G288.Adj b d →
      ¬(c s(a, b) = c s(a, d) ∧ c s(a, b) = c s(b, d)) := by
    intro a b d h1 h2 h3 h4
    exact hne ⟨a, b, d, h1, h2, h3, h4⟩
  let x : Nat → Nat → Int := fun g i => sgn (col c (edgeU g i) (edgeW g i))
  have h1 : ∑ g ∈ range 256, ∑ i ∈ range 36, x g i ^ 2 = 9216 := by
    have hx : ∀ g i, x g i ^ 2 = 1 := fun g i => sgn_sq _
    simp only [hx, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have h2 : ∑ g ∈ range 256, (triList.map fun t =>
      pairSum (x (g ^^^ t.k1) t.i1) (x (g ^^^ t.k2) t.i2) (x (g ^^^ t.k3) t.i3)).sum = -43008 := by
    have hg : ∀ g ∈ range 256, (triList.map fun t =>
        pairSum (x (g ^^^ t.k1) t.i1) (x (g ^^^ t.k2) t.i2) (x (g ^^^ t.k3) t.i3)).sum = -168 := by
      intro g hg
      rw [list_sum_congr triList _ (fun _ => -1)]
      · rw [List.map_const', List.sum_replicate, triList_length]
        norm_num
      · intro t ht
        have hl : triOK (edgeU (g ^^^ t.k1) t.i1) (edgeW (g ^^^ t.k1) t.i1)
            (edgeU (g ^^^ t.k2) t.i2) (edgeW (g ^^^ t.k2) t.i2)
            (edgeU (g ^^^ t.k3) t.i3) (edgeW (g ^^^ t.k3) t.i3) = true :=
          lift_ok (Finset.mem_range.1 hg) ht
        exact tri_contrib c hc hl
    rw [Finset.sum_congr rfl hg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hQ : Qt x = -3072 := by
    unfold Qt
    rw [h1, h2]
    norm_num
  have := Qt_nonneg hB x
  rw [hQ] at this
  norm_num at this

end F288
