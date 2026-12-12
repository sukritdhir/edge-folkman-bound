import Folkman272.Defs
import Folkman272.Data.Cert02

/-! Kernel evaluation of the diagonal dominance test of the blocks 8–11 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_8 : blockPart 8 cert8 0 65 = true := by decide +kernel
theorem blockHi_8 : blockPart 8 cert8 65 64 = true := by decide +kernel
theorem blockLo_9 : blockPart 9 cert9 0 65 = true := by decide +kernel
theorem blockHi_9 : blockPart 9 cert9 65 64 = true := by decide +kernel
theorem blockLo_10 : blockPart 10 cert10 0 65 = true := by decide +kernel
theorem blockHi_10 : blockPart 10 cert10 65 64 = true := by decide +kernel
theorem blockLo_11 : blockPart 11 cert11 0 65 = true := by decide +kernel
theorem blockHi_11 : blockPart 11 cert11 65 64 = true := by decide +kernel

end F272
