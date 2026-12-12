import Folkman272.Defs
import Folkman272.Data.Cert08

/-! Kernel evaluation of the diagonal dominance test of the blocks 32–35 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_32 : blockPart 32 cert32 0 65 = true := by decide +kernel
theorem blockHi_32 : blockPart 32 cert32 65 64 = true := by decide +kernel
theorem blockLo_33 : blockPart 33 cert33 0 65 = true := by decide +kernel
theorem blockHi_33 : blockPart 33 cert33 65 64 = true := by decide +kernel
theorem blockLo_34 : blockPart 34 cert34 0 65 = true := by decide +kernel
theorem blockHi_34 : blockPart 34 cert34 65 64 = true := by decide +kernel
theorem blockLo_35 : blockPart 35 cert35 0 65 = true := by decide +kernel
theorem blockHi_35 : blockPart 35 cert35 65 64 = true := by decide +kernel

end F272
