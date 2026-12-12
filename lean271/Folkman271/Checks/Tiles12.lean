import Folkman271.Checks.T12_0
import Folkman271.Checks.T12_1
import Folkman271.Checks.T12_2
import Folkman271.Checks.T12_3
import Folkman271.Checks.T12_4
import Folkman271.Checks.T12_5
import Folkman271.Checks.T12_6
import Folkman271.Checks.T12_7
import Folkman271.Checks.T12_8
import Folkman271.Checks.T12_9
import Folkman271.Checks.T12_10
import Folkman271.Checks.T12_11

/-! All tiles and row bounds of the block certificate d = 12. -/

namespace F271

theorem tiles_12 (a b : Nat) (ha : a < 12) (hb : b < 12) : tileOK (cfg 12) (g0 a) (g1 a) (g0 b) (g1 b) (bdList 12 a) (bdList 12 b) (cellsOf a) (Ulist 12 a b) (Dllist 12 a) = true := by
  match a, ha with
  | 0, _ => exact tiles_12_0 b hb
  | 1, _ => exact tiles_12_1 b hb
  | 2, _ => exact tiles_12_2 b hb
  | 3, _ => exact tiles_12_3 b hb
  | 4, _ => exact tiles_12_4 b hb
  | 5, _ => exact tiles_12_5 b hb
  | 6, _ => exact tiles_12_6 b hb
  | 7, _ => exact tiles_12_7 b hb
  | 8, _ => exact tiles_12_8 b hb
  | 9, _ => exact tiles_12_9 b hb
  | 10, _ => exact tiles_12_10 b hb
  | 11, _ => exact tiles_12_11 b hb
  | n + 12, h => exact absurd h (by omega)

theorem bounds_12 (a : Nat) (ha : a < 12) : boundOK (Ulist 12 a) (Dllist 12 a) = true := by
  match a, ha with
  | 0, _ => exact bound_12_0
  | 1, _ => exact bound_12_1
  | 2, _ => exact bound_12_2
  | 3, _ => exact bound_12_3
  | 4, _ => exact bound_12_4
  | 5, _ => exact bound_12_5
  | 6, _ => exact bound_12_6
  | 7, _ => exact bound_12_7
  | 8, _ => exact bound_12_8
  | 9, _ => exact bound_12_9
  | 10, _ => exact bound_12_10
  | 11, _ => exact bound_12_11
  | n + 12, h => exact absurd h (by omega)

end F271
