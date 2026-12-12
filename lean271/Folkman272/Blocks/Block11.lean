import Folkman272.Defs
import Folkman272.Data.Cert11

/-! Kernel evaluation of the diagonal dominance test of the blocks 44–47 (rows 0–64 and 65–128). -/

namespace F272

theorem blockLo_44 : blockPart 44 cert44 0 65 = true := by decide +kernel
theorem blockHi_44 : blockPart 44 cert44 65 64 = true := by decide +kernel
theorem blockLo_45 : blockPart 45 cert45 0 65 = true := by decide +kernel
theorem blockHi_45 : blockPart 45 cert45 65 64 = true := by decide +kernel
theorem blockLo_46 : blockPart 46 cert46 0 65 = true := by decide +kernel
theorem blockHi_46 : blockPart 46 cert46 65 64 = true := by decide +kernel
theorem blockLo_47 : blockPart 47 cert47 0 65 = true := by decide +kernel
theorem blockHi_47 : blockPart 47 cert47 65 64 = true := by decide +kernel

end F272
