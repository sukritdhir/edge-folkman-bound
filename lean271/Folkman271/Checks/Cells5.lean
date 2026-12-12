import Folkman271.Defs

/-! Kernel evaluation of the cell table, row groups 10 and 11 (57 rows each). -/

namespace F271

theorem cellsOK_10 : cellsOK 10 = true := by decide +kernel
theorem cellsOK_11 : cellsOK 11 = true := by decide +kernel

end F271
