import Folkman288.Defs
import Folkman288.Data.Cert06

/-! Kernel checks of the block certificates 96–111. -/

namespace F288

theorem block96_ok : blockOK 96 cert96 = true := by decide +kernel
theorem block97_ok : blockOK 97 cert97 = true := by decide +kernel
theorem block98_ok : blockOK 98 cert98 = true := by decide +kernel
theorem block99_ok : blockOK 99 cert99 = true := by decide +kernel
theorem block100_ok : blockOK 100 cert100 = true := by decide +kernel
theorem block101_ok : blockOK 101 cert101 = true := by decide +kernel
theorem block102_ok : blockOK 102 cert102 = true := by decide +kernel
theorem block103_ok : blockOK 103 cert103 = true := by decide +kernel
theorem block104_ok : blockOK 104 cert104 = true := by decide +kernel
theorem block105_ok : blockOK 105 cert105 = true := by decide +kernel
theorem block106_ok : blockOK 106 cert106 = true := by decide +kernel
theorem block107_ok : blockOK 107 cert107 = true := by decide +kernel
theorem block108_ok : blockOK 108 cert108 = true := by decide +kernel
theorem block109_ok : blockOK 109 cert109 = true := by decide +kernel
theorem block110_ok : blockOK 110 cert110 = true := by decide +kernel
theorem block111_ok : blockOK 111 cert111 = true := by decide +kernel

end F288
