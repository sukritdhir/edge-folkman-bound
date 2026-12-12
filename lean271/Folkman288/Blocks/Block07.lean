import Folkman288.Defs
import Folkman288.Data.Cert07

/-! Kernel checks of the block certificates 112–127. -/

namespace F288

theorem block112_ok : blockOK 112 cert112 = true := by decide +kernel
theorem block113_ok : blockOK 113 cert113 = true := by decide +kernel
theorem block114_ok : blockOK 114 cert114 = true := by decide +kernel
theorem block115_ok : blockOK 115 cert115 = true := by decide +kernel
theorem block116_ok : blockOK 116 cert116 = true := by decide +kernel
theorem block117_ok : blockOK 117 cert117 = true := by decide +kernel
theorem block118_ok : blockOK 118 cert118 = true := by decide +kernel
theorem block119_ok : blockOK 119 cert119 = true := by decide +kernel
theorem block120_ok : blockOK 120 cert120 = true := by decide +kernel
theorem block121_ok : blockOK 121 cert121 = true := by decide +kernel
theorem block122_ok : blockOK 122 cert122 = true := by decide +kernel
theorem block123_ok : blockOK 123 cert123 = true := by decide +kernel
theorem block124_ok : blockOK 124 cert124 = true := by decide +kernel
theorem block125_ok : blockOK 125 cert125 = true := by decide +kernel
theorem block126_ok : blockOK 126 cert126 = true := by decide +kernel
theorem block127_ok : blockOK 127 cert127 = true := by decide +kernel

end F288
