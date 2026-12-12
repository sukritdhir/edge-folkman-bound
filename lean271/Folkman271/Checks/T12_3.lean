import Folkman271.Checks.T12_3_0
import Folkman271.Checks.T12_3_1
import Folkman271.Checks.T12_3_2
import Folkman271.Checks.T12_3_3
import Folkman271.Checks.T12_3_4
import Folkman271.Checks.T12_3_5

/-! The tiles and the row bound of the rows of group 3 of the block certificate d = 12. -/

namespace F271

theorem bound_12_3 : boundOK (Ulist 12 3) (Dllist 12 3) = true := by decide +kernel

theorem tiles_12_3 (b : Nat) (hb : b < 12) : tileOK (cfg 12) (g0 3) (g1 3) (g0 b) (g1 b) (bdList 12 3) (bdList 12 b) (cellsOf 3) (Ulist 12 3 b) (Dllist 12 3) = true := by
  match b, hb with
  | 0, _ => exact tile_12_3_0
  | 1, _ => exact tile_12_3_1
  | 2, _ => exact tile_12_3_2
  | 3, _ => exact tile_12_3_3
  | 4, _ => exact tile_12_3_4
  | 5, _ => exact tile_12_3_5
  | 6, _ => exact tile_12_3_6
  | 7, _ => exact tile_12_3_7
  | 8, _ => exact tile_12_3_8
  | 9, _ => exact tile_12_3_9
  | 10, _ => exact tile_12_3_10
  | 11, _ => exact tile_12_3_11
  | n + 12, h => exact absurd h (by omega)

end F271
