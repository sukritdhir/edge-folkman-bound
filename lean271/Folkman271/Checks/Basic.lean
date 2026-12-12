import Folkman271.Defs

/-! Kernel evaluation of the small checks: symmetry and loops of the adjacency matrix, the triangle
table and the budget of Lemma 3. -/

namespace F271

theorem symCheck_eq : symCheck = true := by decide +kernel

theorem irreflCheck_eq : irreflCheck = true := by decide +kernel

theorem triCheck_eq : triCheck = true := by decide +kernel

theorem budgetCheck_eq : budgetCheck = true := by decide +kernel

end F271
