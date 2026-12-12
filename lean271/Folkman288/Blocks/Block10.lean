import Folkman288.Defs
import Folkman288.Data.Cert10

/-! Kernel checks of the block certificates 160–175. -/

namespace F288

theorem block160_ok : blockOK 160 cert160 = true := by decide +kernel
theorem block161_ok : blockOK 161 cert161 = true := by decide +kernel
theorem block162_ok : blockOK 162 cert162 = true := by decide +kernel
theorem block163_ok : blockOK 163 cert163 = true := by decide +kernel
theorem block164_ok : blockOK 164 cert164 = true := by decide +kernel
theorem block165_ok : blockOK 165 cert165 = true := by decide +kernel
theorem block166_ok : blockOK 166 cert166 = true := by decide +kernel
theorem block167_ok : blockOK 167 cert167 = true := by decide +kernel
theorem block168_ok : blockOK 168 cert168 = true := by decide +kernel
theorem block169_ok : blockOK 169 cert169 = true := by decide +kernel
theorem block170_ok : blockOK 170 cert170 = true := by decide +kernel
theorem block171_ok : blockOK 171 cert171 = true := by decide +kernel
theorem block172_ok : blockOK 172 cert172 = true := by decide +kernel
theorem block173_ok : blockOK 173 cert173 = true := by decide +kernel
theorem block174_ok : blockOK 174 cert174 = true := by decide +kernel
theorem block175_ok : blockOK 175 cert175 = true := by decide +kernel

end F288
