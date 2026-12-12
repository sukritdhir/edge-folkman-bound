import Folkman272.Defs
import Folkman272.Data.Cert13

/-! Kernel evaluation of the diagonal dominance test of the blocks 52–55 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_52 : blockPart 52 cert52 0 65 = true := by decide +kernel
theorem blockHi_52 : blockPart 52 cert52 65 64 = true := by decide +kernel
theorem blockLo_53 : blockPart 53 cert53 0 65 = true := by decide +kernel
theorem blockHi_53 : blockPart 53 cert53 65 64 = true := by decide +kernel
theorem blockLo_54 : blockPart 54 cert54 0 65 = true := by decide +kernel
theorem blockHi_54 : blockPart 54 cert54 65 64 = true := by decide +kernel
theorem blockLo_55 : blockPart 55 cert55 0 65 = true := by decide +kernel
theorem blockHi_55 : blockPart 55 cert55 65 64 = true := by decide +kernel

end F272
