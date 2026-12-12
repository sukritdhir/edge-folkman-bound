import Folkman272.Defs
import Folkman272.Data.Cert10

/-! Kernel evaluation of the diagonal dominance test of the blocks 40–43 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_40 : blockPart 40 cert40 0 65 = true := by decide +kernel
theorem blockHi_40 : blockPart 40 cert40 65 64 = true := by decide +kernel
theorem blockLo_41 : blockPart 41 cert41 0 65 = true := by decide +kernel
theorem blockHi_41 : blockPart 41 cert41 65 64 = true := by decide +kernel
theorem blockLo_42 : blockPart 42 cert42 0 65 = true := by decide +kernel
theorem blockHi_42 : blockPart 42 cert42 65 64 = true := by decide +kernel
theorem blockLo_43 : blockPart 43 cert43 0 65 = true := by decide +kernel
theorem blockHi_43 : blockPart 43 cert43 65 64 = true := by decide +kernel

end F272
