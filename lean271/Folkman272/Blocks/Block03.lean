import Folkman272.Defs
import Folkman272.Data.Cert03

/-! Kernel evaluation of the diagonal dominance test of the blocks 12–15 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_12 : blockPart 12 cert12 0 65 = true := by decide +kernel
theorem blockHi_12 : blockPart 12 cert12 65 64 = true := by decide +kernel
theorem blockLo_13 : blockPart 13 cert13 0 65 = true := by decide +kernel
theorem blockHi_13 : blockPart 13 cert13 65 64 = true := by decide +kernel
theorem blockLo_14 : blockPart 14 cert14 0 65 = true := by decide +kernel
theorem blockHi_14 : blockPart 14 cert14 65 64 = true := by decide +kernel
theorem blockLo_15 : blockPart 15 cert15 0 65 = true := by decide +kernel
theorem blockHi_15 : blockPart 15 cert15 65 64 = true := by decide +kernel

end F272
