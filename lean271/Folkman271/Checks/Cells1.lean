import Folkman271.Defs

/-! Kernel evaluation of the cell table, row groups 2 and 3 (57 rows each). -/

namespace F271

theorem cellsOK_2 : cellsOK 2 = true := by decide +kernel
theorem cellsOK_3 : cellsOK 3 = true := by decide +kernel

end F271
