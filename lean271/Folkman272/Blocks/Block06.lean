import Folkman272.Defs
import Folkman272.Data.Cert06

/-! Kernel evaluation of the diagonal dominance test of the blocks 24–27 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_24 : blockPart 24 cert24 0 65 = true := by decide +kernel
theorem blockHi_24 : blockPart 24 cert24 65 64 = true := by decide +kernel
theorem blockLo_25 : blockPart 25 cert25 0 65 = true := by decide +kernel
theorem blockHi_25 : blockPart 25 cert25 65 64 = true := by decide +kernel
theorem blockLo_26 : blockPart 26 cert26 0 65 = true := by decide +kernel
theorem blockHi_26 : blockPart 26 cert26 65 64 = true := by decide +kernel
theorem blockLo_27 : blockPart 27 cert27 0 65 = true := by decide +kernel
theorem blockHi_27 : blockPart 27 cert27 65 64 = true := by decide +kernel

end F272
