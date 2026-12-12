import Folkman272.Defs
import Folkman272.Data.Cert01

/-! Kernel evaluation of the diagonal dominance test of the blocks 4–7 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_4 : blockPart 4 cert4 0 65 = true := by decide +kernel
theorem blockHi_4 : blockPart 4 cert4 65 64 = true := by decide +kernel
theorem blockLo_5 : blockPart 5 cert5 0 65 = true := by decide +kernel
theorem blockHi_5 : blockPart 5 cert5 65 64 = true := by decide +kernel
theorem blockLo_6 : blockPart 6 cert6 0 65 = true := by decide +kernel
theorem blockHi_6 : blockPart 6 cert6 65 64 = true := by decide +kernel
theorem blockLo_7 : blockPart 7 cert7 0 65 = true := by decide +kernel
theorem blockHi_7 : blockPart 7 cert7 65 64 = true := by decide +kernel

end F272
