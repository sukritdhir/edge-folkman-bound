import Folkman272.Defs
import Folkman272.Data.Cert07

/-! Kernel evaluation of the diagonal dominance test of the blocks 28–31 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_28 : blockPart 28 cert28 0 65 = true := by decide +kernel
theorem blockHi_28 : blockPart 28 cert28 65 64 = true := by decide +kernel
theorem blockLo_29 : blockPart 29 cert29 0 65 = true := by decide +kernel
theorem blockHi_29 : blockPart 29 cert29 65 64 = true := by decide +kernel
theorem blockLo_30 : blockPart 30 cert30 0 65 = true := by decide +kernel
theorem blockHi_30 : blockPart 30 cert30 65 64 = true := by decide +kernel
theorem blockLo_31 : blockPart 31 cert31 0 65 = true := by decide +kernel
theorem blockHi_31 : blockPart 31 cert31 65 64 = true := by decide +kernel

end F272
