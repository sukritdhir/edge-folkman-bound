import Folkman288.Defs
import Folkman288.Data.Cert12

/-! Kernel checks of the block certificates 192–207. -/

namespace F288

theorem block192_ok : blockOK 192 cert192 = true := by decide +kernel
theorem block193_ok : blockOK 193 cert193 = true := by decide +kernel
theorem block194_ok : blockOK 194 cert194 = true := by decide +kernel
theorem block195_ok : blockOK 195 cert195 = true := by decide +kernel
theorem block196_ok : blockOK 196 cert196 = true := by decide +kernel
theorem block197_ok : blockOK 197 cert197 = true := by decide +kernel
theorem block198_ok : blockOK 198 cert198 = true := by decide +kernel
theorem block199_ok : blockOK 199 cert199 = true := by decide +kernel
theorem block200_ok : blockOK 200 cert200 = true := by decide +kernel
theorem block201_ok : blockOK 201 cert201 = true := by decide +kernel
theorem block202_ok : blockOK 202 cert202 = true := by decide +kernel
theorem block203_ok : blockOK 203 cert203 = true := by decide +kernel
theorem block204_ok : blockOK 204 cert204 = true := by decide +kernel
theorem block205_ok : blockOK 205 cert205 = true := by decide +kernel
theorem block206_ok : blockOK 206 cert206 = true := by decide +kernel
theorem block207_ok : blockOK 207 cert207 = true := by decide +kernel

end F288
