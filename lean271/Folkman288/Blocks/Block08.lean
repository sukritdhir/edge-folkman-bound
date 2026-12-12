import Folkman288.Defs
import Folkman288.Data.Cert08

/-! Kernel checks of the block certificates 128–143. -/

namespace F288

theorem block128_ok : blockOK 128 cert128 = true := by decide +kernel
theorem block129_ok : blockOK 129 cert129 = true := by decide +kernel
theorem block130_ok : blockOK 130 cert130 = true := by decide +kernel
theorem block131_ok : blockOK 131 cert131 = true := by decide +kernel
theorem block132_ok : blockOK 132 cert132 = true := by decide +kernel
theorem block133_ok : blockOK 133 cert133 = true := by decide +kernel
theorem block134_ok : blockOK 134 cert134 = true := by decide +kernel
theorem block135_ok : blockOK 135 cert135 = true := by decide +kernel
theorem block136_ok : blockOK 136 cert136 = true := by decide +kernel
theorem block137_ok : blockOK 137 cert137 = true := by decide +kernel
theorem block138_ok : blockOK 138 cert138 = true := by decide +kernel
theorem block139_ok : blockOK 139 cert139 = true := by decide +kernel
theorem block140_ok : blockOK 140 cert140 = true := by decide +kernel
theorem block141_ok : blockOK 141 cert141 = true := by decide +kernel
theorem block142_ok : blockOK 142 cert142 = true := by decide +kernel
theorem block143_ok : blockOK 143 cert143 = true := by decide +kernel

end F288
