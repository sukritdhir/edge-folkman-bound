import Folkman288.Defs
import Folkman288.Data.Cert00

/-! Kernel checks of the block certificates 0–15. -/

namespace F288

theorem block0_ok : blockOK 0 cert0 = true := by decide +kernel
theorem block1_ok : blockOK 1 cert1 = true := by decide +kernel
theorem block2_ok : blockOK 2 cert2 = true := by decide +kernel
theorem block3_ok : blockOK 3 cert3 = true := by decide +kernel
theorem block4_ok : blockOK 4 cert4 = true := by decide +kernel
theorem block5_ok : blockOK 5 cert5 = true := by decide +kernel
theorem block6_ok : blockOK 6 cert6 = true := by decide +kernel
theorem block7_ok : blockOK 7 cert7 = true := by decide +kernel
theorem block8_ok : blockOK 8 cert8 = true := by decide +kernel
theorem block9_ok : blockOK 9 cert9 = true := by decide +kernel
theorem block10_ok : blockOK 10 cert10 = true := by decide +kernel
theorem block11_ok : blockOK 11 cert11 = true := by decide +kernel
theorem block12_ok : blockOK 12 cert12 = true := by decide +kernel
theorem block13_ok : blockOK 13 cert13 = true := by decide +kernel
theorem block14_ok : blockOK 14 cert14 = true := by decide +kernel
theorem block15_ok : blockOK 15 cert15 = true := by decide +kernel

end F288
