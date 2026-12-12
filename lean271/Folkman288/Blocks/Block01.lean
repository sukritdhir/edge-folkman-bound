import Folkman288.Defs
import Folkman288.Data.Cert01

/-! Kernel checks of the block certificates 16–31. -/

namespace F288

theorem block16_ok : blockOK 16 cert16 = true := by decide +kernel
theorem block17_ok : blockOK 17 cert17 = true := by decide +kernel
theorem block18_ok : blockOK 18 cert18 = true := by decide +kernel
theorem block19_ok : blockOK 19 cert19 = true := by decide +kernel
theorem block20_ok : blockOK 20 cert20 = true := by decide +kernel
theorem block21_ok : blockOK 21 cert21 = true := by decide +kernel
theorem block22_ok : blockOK 22 cert22 = true := by decide +kernel
theorem block23_ok : blockOK 23 cert23 = true := by decide +kernel
theorem block24_ok : blockOK 24 cert24 = true := by decide +kernel
theorem block25_ok : blockOK 25 cert25 = true := by decide +kernel
theorem block26_ok : blockOK 26 cert26 = true := by decide +kernel
theorem block27_ok : blockOK 27 cert27 = true := by decide +kernel
theorem block28_ok : blockOK 28 cert28 = true := by decide +kernel
theorem block29_ok : blockOK 29 cert29 = true := by decide +kernel
theorem block30_ok : blockOK 30 cert30 = true := by decide +kernel
theorem block31_ok : blockOK 31 cert31 = true := by decide +kernel

end F288
