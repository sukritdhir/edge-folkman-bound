import Folkman272.Defs
import Folkman272.Data.Cert12

/-! Kernel evaluation of the diagonal dominance test of the blocks 48–51 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_48 : blockPart 48 cert48 0 65 = true := by decide +kernel
theorem blockHi_48 : blockPart 48 cert48 65 64 = true := by decide +kernel
theorem blockLo_49 : blockPart 49 cert49 0 65 = true := by decide +kernel
theorem blockHi_49 : blockPart 49 cert49 65 64 = true := by decide +kernel
theorem blockLo_50 : blockPart 50 cert50 0 65 = true := by decide +kernel
theorem blockHi_50 : blockPart 50 cert50 65 64 = true := by decide +kernel
theorem blockLo_51 : blockPart 51 cert51 0 65 = true := by decide +kernel
theorem blockHi_51 : blockPart 51 cert51 65 64 = true := by decide +kernel

end F272
