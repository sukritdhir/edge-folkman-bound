import Folkman288.Defs

/-! Kernel evaluation of `symCheck` (see `Folkman288/Defs.lean`). -/

namespace F288

theorem symCheck_eq : symCheck = true := by decide +kernel

end F288
