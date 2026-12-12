import Folkman288.Defs

/-! Kernel evaluation of `parCheck` (see `Folkman288/Defs.lean`). -/

namespace F288

theorem parCheck_eq : parCheck = true := by decide +kernel

end F288
