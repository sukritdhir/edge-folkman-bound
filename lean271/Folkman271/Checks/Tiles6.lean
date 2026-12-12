import Folkman271.Checks.T6_0
import Folkman271.Checks.T6_1
import Folkman271.Checks.T6_2
import Folkman271.Checks.T6_3
import Folkman271.Checks.T6_4
import Folkman271.Checks.T6_5
import Folkman271.Checks.T6_6
import Folkman271.Checks.T6_7
import Folkman271.Checks.T6_8
import Folkman271.Checks.T6_9
import Folkman271.Checks.T6_10
import Folkman271.Checks.T6_11

/-! All tiles and row bounds of the block certificate d = 6. -/

namespace F271

theorem tiles_6 (a b : Nat) (ha : a < 12) (hb : b < 12) : tileOK (cfg 6) (g0 a) (g1 a) (g0 b) (g1 b) (bdList 6 a) (bdList 6 b) (cellsOf a) (Ulist 6 a b) (Dllist 6 a) = true := by
  match a, ha with
  | 0, _ => exact tiles_6_0 b hb
  | 1, _ => exact tiles_6_1 b hb
  | 2, _ => exact tiles_6_2 b hb
  | 3, _ => exact tiles_6_3 b hb
  | 4, _ => exact tiles_6_4 b hb
  | 5, _ => exact tiles_6_5 b hb
  | 6, _ => exact tiles_6_6 b hb
  | 7, _ => exact tiles_6_7 b hb
  | 8, _ => exact tiles_6_8 b hb
  | 9, _ => exact tiles_6_9 b hb
  | 10, _ => exact tiles_6_10 b hb
  | 11, _ => exact tiles_6_11 b hb
  | n + 12, h => exact absurd h (by omega)

theorem bounds_6 (a : Nat) (ha : a < 12) : boundOK (Ulist 6 a) (Dllist 6 a) = true := by
  match a, ha with
  | 0, _ => exact bound_6_0
  | 1, _ => exact bound_6_1
  | 2, _ => exact bound_6_2
  | 3, _ => exact bound_6_3
  | 4, _ => exact bound_6_4
  | 5, _ => exact bound_6_5
  | 6, _ => exact bound_6_6
  | 7, _ => exact bound_6_7
  | 8, _ => exact bound_6_8
  | 9, _ => exact bound_6_9
  | 10, _ => exact bound_6_10
  | 11, _ => exact bound_6_11
  | n + 12, h => exact absurd h (by omega)

end F271
