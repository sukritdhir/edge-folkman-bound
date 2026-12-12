import Folkman271.Checks.T3_0
import Folkman271.Checks.T3_1
import Folkman271.Checks.T3_2
import Folkman271.Checks.T3_3
import Folkman271.Checks.T3_4
import Folkman271.Checks.T3_5
import Folkman271.Checks.T3_6
import Folkman271.Checks.T3_7
import Folkman271.Checks.T3_8
import Folkman271.Checks.T3_9
import Folkman271.Checks.T3_10
import Folkman271.Checks.T3_11

/-! All tiles and row bounds of the block certificate d = 3. -/

namespace F271

theorem tiles_3 (a b : Nat) (ha : a < 12) (hb : b < 12) : tileOK (cfg 3) (g0 a) (g1 a) (g0 b) (g1 b) (bdList 3 a) (bdList 3 b) (cellsOf a) (Ulist 3 a b) (Dllist 3 a) = true := by
  match a, ha with
  | 0, _ => exact tiles_3_0 b hb
  | 1, _ => exact tiles_3_1 b hb
  | 2, _ => exact tiles_3_2 b hb
  | 3, _ => exact tiles_3_3 b hb
  | 4, _ => exact tiles_3_4 b hb
  | 5, _ => exact tiles_3_5 b hb
  | 6, _ => exact tiles_3_6 b hb
  | 7, _ => exact tiles_3_7 b hb
  | 8, _ => exact tiles_3_8 b hb
  | 9, _ => exact tiles_3_9 b hb
  | 10, _ => exact tiles_3_10 b hb
  | 11, _ => exact tiles_3_11 b hb
  | n + 12, h => exact absurd h (by omega)

theorem bounds_3 (a : Nat) (ha : a < 12) : boundOK (Ulist 3 a) (Dllist 3 a) = true := by
  match a, ha with
  | 0, _ => exact bound_3_0
  | 1, _ => exact bound_3_1
  | 2, _ => exact bound_3_2
  | 3, _ => exact bound_3_3
  | 4, _ => exact bound_3_4
  | 5, _ => exact bound_3_5
  | 6, _ => exact bound_3_6
  | 7, _ => exact bound_3_7
  | 8, _ => exact bound_3_8
  | 9, _ => exact bound_3_9
  | 10, _ => exact bound_3_10
  | 11, _ => exact bound_3_11
  | n + 12, h => exact absurd h (by omega)

end F271
