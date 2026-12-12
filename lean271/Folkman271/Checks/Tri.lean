import Folkman271.Checks.Tri0
import Folkman271.Checks.Tri1
import Folkman271.Checks.Tri2
import Folkman271.Checks.Tri3

/-! All lifted triangles are triangles of G271. -/

namespace F271

theorem triAtG_eq (g : Nat) (hg : g < 12) : triAtG g = true := by
  match g, hg with
  | 0, _ => exact triAtG_0
  | 1, _ => exact triAtG_1
  | 2, _ => exact triAtG_2
  | 3, _ => exact triAtG_3
  | 4, _ => exact triAtG_4
  | 5, _ => exact triAtG_5
  | 6, _ => exact triAtG_6
  | 7, _ => exact triAtG_7
  | 8, _ => exact triAtG_8
  | 9, _ => exact triAtG_9
  | 10, _ => exact triAtG_10
  | 11, _ => exact triAtG_11
  | n + 12, h => exact absurd h (by omega)

end F271
