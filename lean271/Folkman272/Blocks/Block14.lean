import Folkman272.Defs
import Folkman272.Data.Cert14

/-! Kernel evaluation of the diagonal dominance test of the blocks 56–59 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_56 : blockPart 56 cert56 0 65 = true := by decide +kernel
theorem blockHi_56 : blockPart 56 cert56 65 64 = true := by decide +kernel
theorem blockLo_57 : blockPart 57 cert57 0 65 = true := by decide +kernel
theorem blockHi_57 : blockPart 57 cert57 65 64 = true := by decide +kernel
theorem blockLo_58 : blockPart 58 cert58 0 65 = true := by decide +kernel
theorem blockHi_58 : blockPart 58 cert58 65 64 = true := by decide +kernel
theorem blockLo_59 : blockPart 59 cert59 0 65 = true := by decide +kernel
theorem blockHi_59 : blockPart 59 cert59 65 64 = true := by decide +kernel

end F272
