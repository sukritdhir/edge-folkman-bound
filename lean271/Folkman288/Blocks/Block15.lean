import Folkman288.Defs
import Folkman288.Data.Cert15

/-! Kernel checks of the block certificates 240–255. -/

namespace F288

theorem block240_ok : blockOK 240 cert240 = true := by decide +kernel
theorem block241_ok : blockOK 241 cert241 = true := by decide +kernel
theorem block242_ok : blockOK 242 cert242 = true := by decide +kernel
theorem block243_ok : blockOK 243 cert243 = true := by decide +kernel
theorem block244_ok : blockOK 244 cert244 = true := by decide +kernel
theorem block245_ok : blockOK 245 cert245 = true := by decide +kernel
theorem block246_ok : blockOK 246 cert246 = true := by decide +kernel
theorem block247_ok : blockOK 247 cert247 = true := by decide +kernel
theorem block248_ok : blockOK 248 cert248 = true := by decide +kernel
theorem block249_ok : blockOK 249 cert249 = true := by decide +kernel
theorem block250_ok : blockOK 250 cert250 = true := by decide +kernel
theorem block251_ok : blockOK 251 cert251 = true := by decide +kernel
theorem block252_ok : blockOK 252 cert252 = true := by decide +kernel
theorem block253_ok : blockOK 253 cert253 = true := by decide +kernel
theorem block254_ok : blockOK 254 cert254 = true := by decide +kernel
theorem block255_ok : blockOK 255 cert255 = true := by decide +kernel

end F288
