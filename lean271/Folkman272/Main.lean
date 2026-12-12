import Folkman272.Arrows
import Folkman272.Blocks.All

/-!
# The edge Folkman number `F_e(3,3;4)` is at most 272

`F_e(3,3;4)` is the least number of vertices of a graph that contains no `K₄` and in which every
coloring of the edges with two colors has a monochromatic triangle.  The graph `F272.G272` (the
determinant graph G288 over the Galois ring `GR(4,3)` minus a complete bipartite graph `K_{8,8}`, coded
by the data in `Folkman272/Data/Tables.lean`) has both properties, so `F_e(3,3;4) ≤ 272`.

The main theorem is `fe334_le_272`.  Three equivalent forms follow it, so that the statement can be
read in whichever way is most familiar:

* `fe334_le_272_symm`: colorings are symmetric functions `χ : V → V → Bool`, as in `ArrowsOn` of the
  formal proof of Lemma 3 in the supplement of the paper;
* `fe334_le_272_edgeSet`: colorings are functions on the edge set of the graph only;
* `fe334_le_272_sup`: whenever the graph is the union of two graphs, one of them contains a triangle.
-/

namespace F272

/-- Every coloring of the edges of G272 with two colors has a monochromatic triangle. -/
theorem G272_arrows (c : Sym2 (Fin 272) → Bool) :
    ∃ a b d : Fin 272, G272.Adj a b ∧ G272.Adj a d ∧ G272.Adj b d ∧
      c s(a, b) = c s(a, d) ∧ c s(a, b) = c s(b, d) :=
  arrows_of_blocks allPSD c

end F272

/-- **Main theorem: `F_e(3,3;4) ≤ 272`.**  There is a graph on 272 vertices that contains no `K₄`
and in which every coloring of the edges with two colors (`true` and `false`) has a triangle whose
three edges have the same color. -/
theorem fe334_le_272 : ∃ G : SimpleGraph (Fin 272), G.CliqueFree 4 ∧
    ∀ c : Sym2 (Fin 272) → Bool, ∃ a b d : Fin 272, G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧
      c s(a, b) = c s(a, d) ∧ c s(a, b) = c s(b, d) :=
  ⟨F272.G272, F272.G272_cliqueFree, F272.G272_arrows⟩

/-- The main theorem with colorings given as symmetric functions of two vertices. -/
theorem fe334_le_272_symm : ∃ G : SimpleGraph (Fin 272), G.CliqueFree 4 ∧
    ∀ χ : Fin 272 → Fin 272 → Bool, (∀ a b, χ a b = χ b a) →
      ∃ a b d : Fin 272, G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧ χ a b = χ a d ∧ χ a d = χ b d := by
  obtain ⟨G, hG4, hG⟩ := fe334_le_272
  refine ⟨G, hG4, fun χ hχ => ?_⟩
  obtain ⟨a, b, d, h1, h2, h3, e1, e2⟩ := hG (Sym2.lift ⟨χ, hχ⟩)
  rw [Sym2.lift_mk, Sym2.lift_mk] at e1
  rw [Sym2.lift_mk, Sym2.lift_mk] at e2
  exact ⟨a, b, d, h1, h2, h3, e1, e1.symm.trans e2⟩

/-- The main theorem with colorings defined on the edges of the graph only. -/
theorem fe334_le_272_edgeSet : ∃ G : SimpleGraph (Fin 272), G.CliqueFree 4 ∧
    ∀ c : G.edgeSet → Bool, ∃ a b d : Fin 272,
      ∃ (hab : G.Adj a b) (had : G.Adj a d) (hbd : G.Adj b d),
        c ⟨s(a, b), G.mem_edgeSet.2 hab⟩ = c ⟨s(a, d), G.mem_edgeSet.2 had⟩ ∧
        c ⟨s(a, b), G.mem_edgeSet.2 hab⟩ = c ⟨s(b, d), G.mem_edgeSet.2 hbd⟩ := by
  classical
  obtain ⟨G, hG4, hG⟩ := fe334_le_272
  refine ⟨G, hG4, fun c => ?_⟩
  let c' : Sym2 (Fin 272) → Bool := fun e => if h : e ∈ G.edgeSet then c ⟨e, h⟩ else false
  obtain ⟨a, b, d, h1, h2, h3, e1, e2⟩ := hG c'
  refine ⟨a, b, d, h1, h2, h3, ?_, ?_⟩
  · simpa [c', G.mem_edgeSet.2 h1, G.mem_edgeSet.2 h2] using e1
  · simpa [c', G.mem_edgeSet.2 h1, G.mem_edgeSet.2 h3] using e2

/-- The main theorem in the language of graphs: whenever the graph is the union of two graphs, one of
the two contains a triangle. -/
theorem fe334_le_272_sup : ∃ G : SimpleGraph (Fin 272), G.CliqueFree 4 ∧
    ∀ H₁ H₂ : SimpleGraph (Fin 272), H₁ ⊔ H₂ = G → ¬H₁.CliqueFree 3 ∨ ¬H₂.CliqueFree 3 := by
  classical
  obtain ⟨G, hG4, hG⟩ := fe334_le_272
  refine ⟨G, hG4, fun H₁ H₂ hH => ?_⟩
  obtain ⟨a, b, d, h1, h2, h3, e1, e2⟩ := hG fun e => decide (e ∈ H₁.edgeSet)
  have hsplit : ∀ {u v : Fin 272}, G.Adj u v → ¬H₁.Adj u v → H₂.Adj u v := by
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
