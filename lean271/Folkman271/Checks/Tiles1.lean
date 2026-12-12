import Folkman271.Checks.T1_0
import Folkman271.Checks.T1_1
import Folkman271.Checks.T1_2
import Folkman271.Checks.T1_3
import Folkman271.Checks.T1_4
import Folkman271.Checks.T1_5
import Folkman271.Checks.T1_6
import Folkman271.Checks.T1_7
import Folkman271.Checks.T1_8
import Folkman271.Checks.T1_9
import Folkman271.Checks.T1_10
import Folkman271.Checks.T1_11

/-! All tiles and row bounds of the block certificate d = 1. -/

namespace F271

theorem tiles_1 (a b : Nat) (ha : a < 12) (hb : b < 12) : tileOK (cfg 1) (g0 a) (g1 a) (g0 b) (g1 b) (bdList 1 a) (bdList 1 b) (cellsOf a) (Ulist 1 a b) (Dllist 1 a) = true := by
  match a, ha with
  | 0, _ => exact tiles_1_0 b hb
  | 1, _ => exact tiles_1_1 b hb
  | 2, _ => exact tiles_1_2 b hb
  | 3, _ => exact tiles_1_3 b hb
  | 4, _ => exact tiles_1_4 b hb
  | 5, _ => exact tiles_1_5 b hb
  | 6, _ => exact tiles_1_6 b hb
  | 7, _ => exact tiles_1_7 b hb
  | 8, _ => exact tiles_1_8 b hb
  | 9, _ => exact tiles_1_9 b hb
  | 10, _ => exact tiles_1_10 b hb
  | 11, _ => exact tiles_1_11 b hb
  | n + 12, h => exact absurd h (by omega)

theorem bounds_1 (a : Nat) (ha : a < 12) : boundOK (Ulist 1 a) (Dllist 1 a) = true := by
  match a, ha with
  | 0, _ => exact bound_1_0
  | 1, _ => exact bound_1_1
  | 2, _ => exact bound_1_2
  | 3, _ => exact bound_1_3
  | 4, _ => exact bound_1_4
  | 5, _ => exact bound_1_5
  | 6, _ => exact bound_1_6
  | 7, _ => exact bound_1_7
  | 8, _ => exact bound_1_8
  | 9, _ => exact bound_1_9
  | 10, _ => exact bound_1_10
  | 11, _ => exact bound_1_11
  | n + 12, h => exact absurd h (by omega)

end F271
