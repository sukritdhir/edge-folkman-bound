import Folkman271.Defs

/-! Kernel evaluation of the cell table, row groups 0 and 1 (57 rows each). -/

namespace F271

theorem cellsOK_0 : cellsOK 0 = true := by decide +kernel
theorem cellsOK_1 : cellsOK 1 = true := by decide +kernel

end F271
