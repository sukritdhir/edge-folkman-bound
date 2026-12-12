import Folkman288.Defs
import Folkman288.Data.Cert05

/-! Kernel checks of the block certificates 80–95. -/

namespace F288

theorem block80_ok : blockOK 80 cert80 = true := by decide +kernel
theorem block81_ok : blockOK 81 cert81 = true := by decide +kernel
theorem block82_ok : blockOK 82 cert82 = true := by decide +kernel
theorem block83_ok : blockOK 83 cert83 = true := by decide +kernel
theorem block84_ok : blockOK 84 cert84 = true := by decide +kernel
theorem block85_ok : blockOK 85 cert85 = true := by decide +kernel
theorem block86_ok : blockOK 86 cert86 = true := by decide +kernel
theorem block87_ok : blockOK 87 cert87 = true := by decide +kernel
theorem block88_ok : blockOK 88 cert88 = true := by decide +kernel
theorem block89_ok : blockOK 89 cert89 = true := by decide +kernel
theorem block90_ok : blockOK 90 cert90 = true := by decide +kernel
theorem block91_ok : blockOK 91 cert91 = true := by decide +kernel
theorem block92_ok : blockOK 92 cert92 = true := by decide +kernel
theorem block93_ok : blockOK 93 cert93 = true := by decide +kernel
theorem block94_ok : blockOK 94 cert94 = true := by decide +kernel
theorem block95_ok : blockOK 95 cert95 = true := by decide +kernel

end F288
