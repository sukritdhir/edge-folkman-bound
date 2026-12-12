import Folkman272.Defs
import Folkman272.Data.Cert05

/-! Kernel evaluation of the diagonal dominance test of the blocks 20–23 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_20 : blockPart 20 cert20 0 65 = true := by decide +kernel
theorem blockHi_20 : blockPart 20 cert20 65 64 = true := by decide +kernel
theorem blockLo_21 : blockPart 21 cert21 0 65 = true := by decide +kernel
theorem blockHi_21 : blockPart 21 cert21 65 64 = true := by decide +kernel
theorem blockLo_22 : blockPart 22 cert22 0 65 = true := by decide +kernel
theorem blockHi_22 : blockPart 22 cert22 65 64 = true := by decide +kernel
theorem blockLo_23 : blockPart 23 cert23 0 65 = true := by decide +kernel
theorem blockHi_23 : blockPart 23 cert23 65 64 = true := by decide +kernel

end F272
