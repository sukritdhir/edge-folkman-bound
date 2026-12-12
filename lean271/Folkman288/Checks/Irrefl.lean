import Folkman288.Defs

/-! Kernel evaluation of `irreflCheck` (see `Folkman288/Defs.lean`). -/

namespace F288

theorem irreflCheck_eq : irreflCheck = true := by decide +kernel

end F288
