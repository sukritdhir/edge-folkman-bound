import Folkman288.Arrows
import Folkman288.Blocks.All

/-!
# The edge Folkman number `F_e(3,3;4)` is at most 288

`F_e(3,3;4)` is the least number of vertices of a graph that contains no `K₄` and in which every
coloring of the edges with two colors has a monochromatic triangle.  The graph `F288.G288` (the
determinant graph over the Galois ring `GR(4,3)`, coded by the data in `Data/Tables.lean`) has both
properties, so `F_e(3,3;4) ≤ 288`.

The main theorem is `fe334_le_288`.  Three equivalent forms follow it, so that the statement can be
read in whichever way is most familiar:

* `fe334_le_288_symm`: colorings are symmetric functions `χ : V → V → Bool`, as in `ArrowsOn` of the
  formal proof of Lemma 3 in the supplement of the paper;
* `fe334_le_288_edgeSet`: colorings are functions on the edge set of the graph only;
* `fe334_le_288_sup`: whenever the graph is the union of two graphs, one of them contains a triangle.
-/

namespace F288

/-- Every coloring of the edges of G288 with two colors has a monochromatic triangle. -/
theorem G288_arrows (c : Sym2 (Fin 288) → Bool) :
    ∃ a b d : Fin 288, G288.Adj a b ∧ G288.Adj a d ∧ G288.Adj b d ∧
      c s(a, b) = c s(a, d) ∧ c s(a, b) = c s(b, d) :=
  arrows_of_blocks allPSD c

end F288

/-- **Main theorem: `F_e(3,3;4) ≤ 288`.**  There is a graph on 288 vertices that contains no `K₄`
and in which every coloring of the edges with two colors (`true` and `false`) has a triangle whose
three edges have the same color. -/
theorem fe334_le_288 : ∃ G : SimpleGraph (Fin 288), G.CliqueFree 4 ∧
    ∀ c : Sym2 (Fin 288) → Bool, ∃ a b d : Fin 288, G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧
      c s(a, b) = c s(a, d) ∧ c s(a, b) = c s(b, d) :=
  ⟨F288.G288, F288.G288_cliqueFree, F288.G288_arrows⟩

/-- The main theorem with colorings given as symmetric functions of two vertices. -/
theorem fe334_le_288_symm : ∃ G : SimpleGraph (Fin 288), G.CliqueFree 4 ∧
    ∀ χ : Fin 288 → Fin 288 → Bool, (∀ a b, χ a b = χ b a) →
      ∃ a b d : Fin 288, G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧ χ a b = χ a d ∧ χ a d = χ b d := by
  obtain ⟨G, hG4, hG⟩ := fe334_le_288
  refine ⟨G, hG4, fun χ hχ => ?_⟩
  obtain ⟨a, b, d, h1, h2, h3, e1, e2⟩ := hG (Sym2.lift ⟨χ, hχ⟩)
  rw [Sym2.lift_mk, Sym2.lift_mk] at e1
  rw [Sym2.lift_mk, Sym2.lift_mk] at e2
  exact ⟨a, b, d, h1, h2, h3, e1, e1.symm.trans e2⟩

/-- The main theorem with colorings defined on the edges of the graph only. -/
theorem fe334_le_288_edgeSet : ∃ G : SimpleGraph (Fin 288), G.CliqueFree 4 ∧
    ∀ c : G.edgeSet → Bool, ∃ a b d : Fin 288,
      ∃ (hab : G.Adj a b) (had : G.Adj a d) (hbd : G.Adj b d),
        c ⟨s(a, b), G.mem_edgeSet.2 hab⟩ = c ⟨s(a, d), G.mem_edgeSet.2 had⟩ ∧
        c ⟨s(a, b), G.mem_edgeSet.2 hab⟩ = c ⟨s(b, d), G.mem_edgeSet.2 hbd⟩ := by
  classical
  obtain ⟨G, hG4, hG⟩ := fe334_le_288
  refine ⟨G, hG4, fun c => ?_⟩
  let c' : Sym2 (Fin 288) → Bool := fun e => if h : e ∈ G.edgeSet then c ⟨e, h⟩ else false
  obtain ⟨a, b, d, h1, h2, h3, e1, e2⟩ := hG c'
  refine ⟨a, b, d, h1, h2, h3, ?_, ?_⟩
  · simpa [c', G.mem_edgeSet.2 h1, G.mem_edgeSet.2 h2] using e1
  · simpa [c', G.mem_edgeSet.2 h1, G.mem_edgeSet.2 h3] using e2

/-- The main theorem in the language of graphs: whenever the graph is the union of two graphs, one of
the two contains a triangle. -/
theorem fe334_le_288_sup : ∃ G : SimpleGraph (Fin 288), G.CliqueFree 4 ∧
    ∀ H₁ H₂ : SimpleGraph (Fin 288), H₁ ⊔ H₂ = G → ¬H₁.CliqueFree 3 ∨ ¬H₂.CliqueFree 3 := by
  classical
  obtain ⟨G, hG4, hG⟩ := fe334_le_288
  refine ⟨G, hG4, fun H₁ H₂ hH => ?_⟩
  obtain ⟨a, b, d, h1, h2, h3, e1, e2⟩ := hG fun e => decide (e ∈ H₁.edgeSet)
  have hsplit : ∀ {u v : Fin 288}, G.Adj u v → ¬H₁.Adj u v → H₂.Adj u v := by
    intro u v huv hn
    rw [← hH, SimpleGraph.sup_adj] at huv
    exact huv.resolve_left hn
  by_cases hc : H₁.Adj a b
  · left
    have hc2 : H₁.Adj a d := by simpa [hc] using e1
    have hc3 : H₁.Adj b d := by simpa [hc] using e2
    intro hf
    exact hf {a, b, d} (SimpleGraph.is3Clique_triple_iff.2 ⟨hc, hc2, hc3⟩)
  · right
    have hc2 : ¬H₁.Adj a d := by simpa [hc] using e1
    have hc3 : ¬H₁.Adj b d := by simpa [hc] using e2
    intro hf
    exact hf {a, b, d}
      (SimpleGraph.is3Clique_triple_iff.2 ⟨hsplit h1 hc, hsplit h2 hc2, hsplit h3 hc3⟩)
