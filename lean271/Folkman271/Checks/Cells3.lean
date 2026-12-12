import Folkman271.Defs

/-! Kernel evaluation of the cell table, row groups 6 and 7 (57 rows each). -/

namespace F271

theorem cellsOK_6 : cellsOK 6 = true := by decide +kernel
theorem cellsOK_7 : cellsOK 7 = true := by decide +kernel

end F271
