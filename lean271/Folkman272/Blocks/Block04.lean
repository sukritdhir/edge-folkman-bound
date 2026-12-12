import Folkman272.Defs
import Folkman272.Data.Cert04

/-! Kernel evaluation of the diagonal dominance test of the blocks 16–19 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_16 : blockPart 16 cert16 0 65 = true := by decide +kernel
theorem blockHi_16 : blockPart 16 cert16 65 64 = true := by decide +kernel
theorem blockLo_17 : blockPart 17 cert17 0 65 = true := by decide +kernel
theorem blockHi_17 : blockPart 17 cert17 65 64 = true := by decide +kernel
theorem blockLo_18 : blockPart 18 cert18 0 65 = true := by decide +kernel
theorem blockHi_18 : blockPart 18 cert18 65 64 = true := by decide +kernel
theorem blockLo_19 : blockPart 19 cert19 0 65 = true := by decide +kernel
theorem blockHi_19 : blockPart 19 cert19 65 64 = true := by decide +kernel

end F272
