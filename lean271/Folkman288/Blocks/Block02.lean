import Folkman288.Defs
import Folkman288.Data.Cert02

/-! Kernel checks of the block certificates 32–47. -/

namespace F288

theorem block32_ok : blockOK 32 cert32 = true := by decide +kernel
theorem block33_ok : blockOK 33 cert33 = true := by decide +kernel
theorem block34_ok : blockOK 34 cert34 = true := by decide +kernel
theorem block35_ok : blockOK 35 cert35 = true := by decide +kernel
theorem block36_ok : blockOK 36 cert36 = true := by decide +kernel
theorem block37_ok : blockOK 37 cert37 = true := by decide +kernel
theorem block38_ok : blockOK 38 cert38 = true := by decide +kernel
theorem block39_ok : blockOK 39 cert39 = true := by decide +kernel
theorem block40_ok : blockOK 40 cert40 = true := by decide +kernel
theorem block41_ok : blockOK 41 cert41 = true := by decide +kernel
theorem block42_ok : blockOK 42 cert42 = true := by decide +kernel
theorem block43_ok : blockOK 43 cert43 = true := by decide +kernel
theorem block44_ok : blockOK 44 cert44 = true := by decide +kernel
theorem block45_ok : blockOK 45 cert45 = true := by decide +kernel
theorem block46_ok : blockOK 46 cert46 = true := by decide +kernel
theorem block47_ok : blockOK 47 cert47 = true := by decide +kernel

end F288
