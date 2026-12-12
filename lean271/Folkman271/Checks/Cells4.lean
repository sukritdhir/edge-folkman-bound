import Folkman271.Defs

/-! Kernel evaluation of the cell table, row groups 8 and 9 (57 rows each). -/

namespace F271

theorem cellsOK_8 : cellsOK 8 = true := by decide +kernel
theorem cellsOK_9 : cellsOK 9 = true := by decide +kernel

end F271
