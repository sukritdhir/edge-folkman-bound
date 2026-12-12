import Folkman272.Defs

/-! Kernel evaluation: the adjacency matrix of G272 is symmetric and has no loops. -/

namespace F272

theorem symCheck_eq : symCheck = true := by decide +kernel

theorem irreflCheck_eq : irreflCheck = true := by decide +kernel

end F272
