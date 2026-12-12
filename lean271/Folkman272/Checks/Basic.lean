import Folkman272.Defs

/-! Kernel evaluation of the small checks: the triangle table, the symmetry of the cells, the
orthogonality of the characters and the budget of Lemma 3. -/

namespace F272

theorem triCheck_eq : triCheck = true := by decide +kernel

theorem cellSymCheck_eq : cellSymCheck = true := by decide +kernel

theorem orth64Check_eq : orth64Check = true := by decide +kernel

theorem budgetCheck_eq : budgetCheck = true := by decide +kernel

end F272
