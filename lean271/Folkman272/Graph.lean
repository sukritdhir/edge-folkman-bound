import Mathlib.Combinatorics.SimpleGraph.Clique
import Folkman272.Defs
import Folkman272.Checks.Sym
import Folkman272.Checks.K4

/-!
# The graph G272 and its K4-freeness

G272 is G288 minus a complete bipartite graph `K_{8,8}`, with its vertices numbered `0, …, 271`.
-/

namespace F272

theorem adj_lt {u v : Nat} (h : adj u v = true) : u < 272 ∧ v < 272 := by
  simp only [adj, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem adj_symm (u v : Nat) : adj u v = adj v u := by
  by_cases hu : u < 272
  · by_cases hv : v < 272
    · have := List.all_eq_true.1 (List.all_eq_true.1 symCheck_eq u (List.mem_range.2 hu)) v
        (List.mem_range.2 hv)
      simpa using this
    · simp [adj, hv]
  · simp [adj, hu]

theorem adj_irrefl (u : Nat) : adj u u = false := by
  by_cases hu : u < 272
  · have := List.all_eq_true.1 irreflCheck_eq u (List.mem_range.2 hu)
    simpa using this
  · simp [adj, hu]

/-- The graph G272 on the vertex set `Fin 272`. -/
def G272 : SimpleGraph (Fin 272) where
  Adj u v := adj u.val v.val = true
  symm := ⟨fun u v h => by rw [adj_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [adj_irrefl] at h; exact Bool.false_ne_true h⟩

theorem testBit_row {u v : Nat} (hu : u < 272) (hv : v < 272) : (row u).testBit v = adj u v := by
  simp [adj, hu, hv]

theorem mem_nbList {u v : Nat} (h : adj u v = true) : v ∈ nbList u := by
  unfold nbList
  rw [List.mem_filter]
  exact ⟨List.mem_range.2 (adj_lt h).2, h⟩

theorem no_k4_aux {u v w x : Nat} (huv : u < v) (h1 : adj u v = true) (h2 : adj u w = true)
    (h3 : adj u x = true) (h4 : adj v w = true) (h5 : adj v x = true) (h6 : adj w x = true) : False := by
  have hu := (adj_lt h1).1
  have hv := (adj_lt h1).2
  have hw := (adj_lt h2).2
  have hx := (adj_lt h3).2
  have hA := k4At_eq u hu
  unfold k4At at hA
  have hB := List.all_eq_true.1 hA v (mem_nbList h1)
  simp only [huv, decide_true, Bool.not_true, Bool.false_or] at hB
  have hC := List.all_eq_true.1 hB w (mem_nbList h2)
  simp only [h4, Bool.not_true, Bool.false_or, beq_iff_eq] at hC
  have hy := congrArg (fun n => Nat.testBit n x) hC
  simp only [Nat.testBit_and, Nat.zero_testBit] at hy
  rw [testBit_row hu hx, testBit_row hv hx, testBit_row hw hx, h3, h5, h6] at hy
  simp at hy

theorem no_k4 {a b c d : Nat} (hab : adj a b = true) (hac : adj a c = true) (had : adj a d = true)
    (hbc : adj b c = true) (hbd : adj b d = true) (hcd : adj c d = true) : False := by
  rcases lt_trichotomy a b with h | h | h
  · exact no_k4_aux h hab hac had hbc hbd hcd
  · subst h; rw [adj_irrefl] at hab; exact Bool.false_ne_true hab
  · exact no_k4_aux h (by rwa [adj_symm]) hbc hbd hac had hcd

/-- G272 contains no complete graph on four vertices. -/
theorem G272_cliqueFree : G272.CliqueFree 4 := by
  intro s hs
  obtain ⟨a, ha⟩ : s.Nonempty := by
    rw [← Finset.card_pos, hs.card_eq]; decide
  have h3 := hs.erase_of_mem ha
  rw [SimpleGraph.is3Clique_iff] at h3
  obtain ⟨b, c, d, hbc, hbd, hcd, he⟩ := h3
  have hmem : ∀ z, z ∈ ({b, c, d} : Finset (Fin 272)) → z ∈ s.erase a := by
    intro z hz; rw [he]; exact hz
  have hadj : ∀ z, z ∈ ({b, c, d} : Finset (Fin 272)) → G272.Adj a z := by
    intro z hz
    have hz' := hmem z hz
    rw [Finset.mem_erase] at hz'
    exact hs.isClique ha hz'.2 (Ne.symm hz'.1)
  have hab := hadj b (by simp)
  have hac := hadj c (by simp)
  have had := hadj d (by simp)
  exact no_k4 hab hac had hbc hbd hcd

end F272
