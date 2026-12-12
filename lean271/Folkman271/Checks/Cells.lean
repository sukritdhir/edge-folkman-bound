import Folkman271.Checks.Cells0
import Folkman271.Checks.Cells1
import Folkman271.Checks.Cells2
import Folkman271.Checks.Cells3
import Folkman271.Checks.Cells4
import Folkman271.Checks.Cells5

/-! The cell table, one part for each group of 57 rows. -/

namespace F271

theorem cellsOK_eq (a : Nat) (ha : a < 12) : cellsOK a = true := by
  match a, ha with
  | 0, _ => exact cellsOK_0
  | 1, _ => exact cellsOK_1
  | 2, _ => exact cellsOK_2
  | 3, _ => exact cellsOK_3
  | 4, _ => exact cellsOK_4
  | 5, _ => exact cellsOK_5
  | 6, _ => exact cellsOK_6
  | 7, _ => exact cellsOK_7
  | 8, _ => exact cellsOK_8
  | 9, _ => exact cellsOK_9
  | 10, _ => exact cellsOK_10
  | 11, _ => exact cellsOK_11
  | n + 12, h => exact absurd h (by omega)

end F271
