import Folkman271.Checks.T12_9_0
import Folkman271.Checks.T12_9_1
import Folkman271.Checks.T12_9_2
import Folkman271.Checks.T12_9_3
import Folkman271.Checks.T12_9_4
import Folkman271.Checks.T12_9_5

/-! The tiles and the row bound of the rows of group 9 of the block certificate d = 12. -/

namespace F271

theorem bound_12_9 : boundOK (Ulist 12 9) (Dllist 12 9) = true := by decide +kernel

theorem tiles_12_9 (b : Nat) (hb : b < 12) : tileOK (cfg 12) (g0 9) (g1 9) (g0 b) (g1 b) (bdList 12 9) (bdList 12 b) (cellsOf 9) (Ulist 12 9 b) (Dllist 12 9) = true := by
  match b, hb with
  | 0, _ => exact tile_12_9_0
  | 1, _ => exact tile_12_9_1
  | 2, _ => exact tile_12_9_2
  | 3, _ => exact tile_12_9_3
  | 4, _ => exact tile_12_9_4
  | 5, _ => exact tile_12_9_5
  | 6, _ => exact tile_12_9_6
  | 7, _ => exact tile_12_9_7
  | 8, _ => exact tile_12_9_8
  | 9, _ => exact tile_12_9_9
  | 10, _ => exact tile_12_9_10
  | 11, _ => exact tile_12_9_11
  | n + 12, h => exact absurd h (by omega)

end F271
