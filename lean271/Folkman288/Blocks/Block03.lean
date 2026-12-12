import Folkman288.Defs
import Folkman288.Data.Cert03

/-! Kernel checks of the block certificates 48–63. -/

namespace F288

theorem block48_ok : blockOK 48 cert48 = true := by decide +kernel
theorem block49_ok : blockOK 49 cert49 = true := by decide +kernel
theorem block50_ok : blockOK 50 cert50 = true := by decide +kernel
theorem block51_ok : blockOK 51 cert51 = true := by decide +kernel
theorem block52_ok : blockOK 52 cert52 = true := by decide +kernel
theorem block53_ok : blockOK 53 cert53 = true := by decide +kernel
theorem block54_ok : blockOK 54 cert54 = true := by decide +kernel
theorem block55_ok : blockOK 55 cert55 = true := by decide +kernel
theorem block56_ok : blockOK 56 cert56 = true := by decide +kernel
theorem block57_ok : blockOK 57 cert57 = true := by decide +kernel
theorem block58_ok : blockOK 58 cert58 = true := by decide +kernel
theorem block59_ok : blockOK 59 cert59 = true := by decide +kernel
theorem block60_ok : blockOK 60 cert60 = true := by decide +kernel
theorem block61_ok : blockOK 61 cert61 = true := by decide +kernel
theorem block62_ok : blockOK 62 cert62 = true := by decide +kernel
theorem block63_ok : blockOK 63 cert63 = true := by decide +kernel

end F288
