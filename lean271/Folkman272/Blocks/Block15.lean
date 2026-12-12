import Folkman272.Defs
import Folkman272.Data.Cert15

/-! Kernel evaluation of the diagonal dominance test of the blocks 60–63 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_60 : blockPart 60 cert60 0 65 = true := by decide +kernel
theorem blockHi_60 : blockPart 60 cert60 65 64 = true := by decide +kernel
theorem blockLo_61 : blockPart 61 cert61 0 65 = true := by decide +kernel
theorem blockHi_61 : blockPart 61 cert61 65 64 = true := by decide +kernel
theorem blockLo_62 : blockPart 62 cert62 0 65 = true := by decide +kernel
theorem blockHi_62 : blockPart 62 cert62 65 64 = true := by decide +kernel
theorem blockLo_63 : blockPart 63 cert63 0 65 = true := by decide +kernel
theorem blockHi_63 : blockPart 63 cert63 65 64 = true := by decide +kernel

end F272
