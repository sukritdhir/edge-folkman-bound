import Folkman271.Checks.T2_0
import Folkman271.Checks.T2_1
import Folkman271.Checks.T2_2
import Folkman271.Checks.T2_3
import Folkman271.Checks.T2_4
import Folkman271.Checks.T2_5
import Folkman271.Checks.T2_6
import Folkman271.Checks.T2_7
import Folkman271.Checks.T2_8
import Folkman271.Checks.T2_9
import Folkman271.Checks.T2_10
import Folkman271.Checks.T2_11

/-! All tiles and row bounds of the block certificate d = 2. -/

namespace F271

theorem tiles_2 (a b : Nat) (ha : a < 12) (hb : b < 12) : tileOK (cfg 2) (g0 a) (g1 a) (g0 b) (g1 b) (bdList 2 a) (bdList 2 b) (cellsOf a) (Ulist 2 a b) (Dllist 2 a) = true := by
  match a, ha with
  | 0, _ => exact tiles_2_0 b hb
  | 1, _ => exact tiles_2_1 b hb
  | 2, _ => exact tiles_2_2 b hb
  | 3, _ => exact tiles_2_3 b hb
  | 4, _ => exact tiles_2_4 b hb
  | 5, _ => exact tiles_2_5 b hb
  | 6, _ => exact tiles_2_6 b hb
  | 7, _ => exact tiles_2_7 b hb
  | 8, _ => exact tiles_2_8 b hb
  | 9, _ => exact tiles_2_9 b hb
  | 10, _ => exact tiles_2_10 b hb
  | 11, _ => exact tiles_2_11 b hb
  | n + 12, h => exact absurd h (by omega)

theorem bounds_2 (a : Nat) (ha : a < 12) : boundOK (Ulist 2 a) (Dllist 2 a) = true := by
  match a, ha with
  | 0, _ => exact bound_2_0
  | 1, _ => exact bound_2_1
  | 2, _ => exact bound_2_2
  | 3, _ => exact bound_2_3
  | 4, _ => exact bound_2_4
  | 5, _ => exact bound_2_5
  | 6, _ => exact bound_2_6
  | 7, _ => exact bound_2_7
  | 8, _ => exact bound_2_8
  | 9, _ => exact bound_2_9
  | 10, _ => exact bound_2_10
  | 11, _ => exact bound_2_11
  | n + 12, h => exact absurd h (by omega)

end F271
