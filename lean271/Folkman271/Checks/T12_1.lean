import Folkman271.Checks.T12_1_0
import Folkman271.Checks.T12_1_1
import Folkman271.Checks.T12_1_2
import Folkman271.Checks.T12_1_3
import Folkman271.Checks.T12_1_4
import Folkman271.Checks.T12_1_5

/-! The tiles and the row bound of the rows of group 1 of the block certificate d = 12. -/

namespace F271

theorem bound_12_1 : boundOK (Ulist 12 1) (Dllist 12 1) = true := by decide +kernel

theorem tiles_12_1 (b : Nat) (hb : b < 12) : tileOK (cfg 12) (g0 1) (g1 1) (g0 b) (g1 b) (bdList 12 1) (bdList 12 b) (cellsOf 1) (Ulist 12 1 b) (Dllist 12 1) = true := by
  match b, hb with
  | 0, _ => exact tile_12_1_0
  | 1, _ => exact tile_12_1_1
  | 2, _ => exact tile_12_1_2
  | 3, _ => exact tile_12_1_3
  | 4, _ => exact tile_12_1_4
  | 5, _ => exact tile_12_1_5
  | 6, _ => exact tile_12_1_6
  | 7, _ => exact tile_12_1_7
  | 8, _ => exact tile_12_1_8
  | 9, _ => exact tile_12_1_9
  | 10, _ => exact tile_12_1_10
  | 11, _ => exact tile_12_1_11
  | n + 12, h => exact absurd h (by omega)

end F271
