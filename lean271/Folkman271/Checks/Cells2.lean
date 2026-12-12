import Folkman271.Defs

/-! Kernel evaluation of the cell table, row groups 4 and 5 (57 rows each). -/

namespace F271

theorem cellsOK_4 : cellsOK 4 = true := by decide +kernel
theorem cellsOK_5 : cellsOK 5 = true := by decide +kernel

end F271
