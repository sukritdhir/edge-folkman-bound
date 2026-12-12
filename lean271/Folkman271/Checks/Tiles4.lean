import Folkman271.Checks.T4_0
import Folkman271.Checks.T4_1
import Folkman271.Checks.T4_2
import Folkman271.Checks.T4_3
import Folkman271.Checks.T4_4
import Folkman271.Checks.T4_5
import Folkman271.Checks.T4_6
import Folkman271.Checks.T4_7
import Folkman271.Checks.T4_8
import Folkman271.Checks.T4_9
import Folkman271.Checks.T4_10
import Folkman271.Checks.T4_11

/-! All tiles and row bounds of the block certificate d = 4. -/

namespace F271

theorem tiles_4 (a b : Nat) (ha : a < 12) (hb : b < 12) : tileOK (cfg 4) (g0 a) (g1 a) (g0 b) (g1 b) (bdList 4 a) (bdList 4 b) (cellsOf a) (Ulist 4 a b) (Dllist 4 a) = true := by
  match a, ha with
  | 0, _ => exact tiles_4_0 b hb
  | 1, _ => exact tiles_4_1 b hb
  | 2, _ => exact tiles_4_2 b hb
  | 3, _ => exact tiles_4_3 b hb
  | 4, _ => exact tiles_4_4 b hb
  | 5, _ => exact tiles_4_5 b hb
  | 6, _ => exact tiles_4_6 b hb
  | 7, _ => exact tiles_4_7 b hb
  | 8, _ => exact tiles_4_8 b hb
  | 9, _ => exact tiles_4_9 b hb
  | 10, _ => exact tiles_4_10 b hb
  | 11, _ => exact tiles_4_11 b hb
  | n + 12, h => exact absurd h (by omega)

theorem bounds_4 (a : Nat) (ha : a < 12) : boundOK (Ulist 4 a) (Dllist 4 a) = true := by
  match a, ha with
  | 0, _ => exact bound_4_0
  | 1, _ => exact bound_4_1
  | 2, _ => exact bound_4_2
  | 3, _ => exact bound_4_3
  | 4, _ => exact bound_4_4
  | 5, _ => exact bound_4_5
  | 6, _ => exact bound_4_6
  | 7, _ => exact bound_4_7
  | 8, _ => exact bound_4_8
  | 9, _ => exact bound_4_9
  | 10, _ => exact bound_4_10
  | 11, _ => exact bound_4_11
  | n + 12, h => exact absurd h (by omega)

end F271
