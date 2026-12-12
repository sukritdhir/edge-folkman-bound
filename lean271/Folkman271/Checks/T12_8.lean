import Folkman271.Checks.T12_8_0
import Folkman271.Checks.T12_8_1
import Folkman271.Checks.T12_8_2
import Folkman271.Checks.T12_8_3
import Folkman271.Checks.T12_8_4
import Folkman271.Checks.T12_8_5

/-! The tiles and the row bound of the rows of group 8 of the block certificate d = 12. -/

namespace F271

theorem bound_12_8 : boundOK (Ulist 12 8) (Dllist 12 8) = true := by decide +kernel

theorem tiles_12_8 (b : Nat) (hb : b < 12) : tileOK (cfg 12) (g0 8) (g1 8) (g0 b) (g1 b) (bdList 12 8) (bdList 12 b) (cellsOf 8) (Ulist 12 8 b) (Dllist 12 8) = true := by
  match b, hb with
  | 0, _ => exact tile_12_8_0
  | 1, _ => exact tile_12_8_1
  | 2, _ => exact tile_12_8_2
  | 3, _ => exact tile_12_8_3
  | 4, _ => exact tile_12_8_4
  | 5, _ => exact tile_12_8_5
  | 6, _ => exact tile_12_8_6
  | 7, _ => exact tile_12_8_7
  | 8, _ => exact tile_12_8_8
  | 9, _ => exact tile_12_8_9
  | 10, _ => exact tile_12_8_10
  | 11, _ => exact tile_12_8_11
  | n + 12, h => exact absurd h (by omega)

end F271
