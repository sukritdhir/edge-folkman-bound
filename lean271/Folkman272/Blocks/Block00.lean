import Folkman272.Defs
import Folkman272.Data.Cert00

/-! Kernel evaluation of the diagonal dominance test of the blocks 0–3 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_0 : blockPart 0 cert0 0 65 = true := by decide +kernel
theorem blockHi_0 : blockPart 0 cert0 65 64 = true := by decide +kernel
theorem blockLo_1 : blockPart 1 cert1 0 65 = true := by decide +kernel
theorem blockHi_1 : blockPart 1 cert1 65 64 = true := by decide +kernel
theorem blockLo_2 : blockPart 2 cert2 0 65 = true := by decide +kernel
theorem blockHi_2 : blockPart 2 cert2 65 64 = true := by decide +kernel
theorem blockLo_3 : blockPart 3 cert3 0 65 = true := by decide +kernel
theorem blockHi_3 : blockPart 3 cert3 65 64 = true := by decide +kernel

end F272
