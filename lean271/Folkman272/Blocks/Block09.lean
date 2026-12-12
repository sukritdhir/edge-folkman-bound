import Folkman272.Defs
import Folkman272.Data.Cert09

/-! Kernel evaluation of the diagonal dominance test of the blocks 36–39 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_36 : blockPart 36 cert36 0 65 = true := by decide +kernel
theorem blockHi_36 : blockPart 36 cert36 65 64 = true := by decide +kernel
theorem blockLo_37 : blockPart 37 cert37 0 65 = true := by decide +kernel
theorem blockHi_37 : blockPart 37 cert37 65 64 = true := by decide +kernel
theorem blockLo_38 : blockPart 38 cert38 0 65 = true := by decide +kernel
theorem blockHi_38 : blockPart 38 cert38 65 64 = true := by decide +kernel
theorem blockLo_39 : blockPart 39 cert39 0 65 = true := by decide +kernel
theorem blockHi_39 : blockPart 39 cert39 65 64 = true := by decide +kernel

end F272
