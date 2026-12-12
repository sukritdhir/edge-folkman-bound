import Folkman271.Checks.T12_2_0
import Folkman271.Checks.T12_2_1
import Folkman271.Checks.T12_2_2
import Folkman271.Checks.T12_2_3
import Folkman271.Checks.T12_2_4
import Folkman271.Checks.T12_2_5

/-! The tiles and the row bound of the rows of group 2 of the block certificate d = 12. -/

namespace F271

theorem bound_12_2 : boundOK (Ulist 12 2) (Dllist 12 2) = true := by decide +kernel

theorem tiles_12_2 (b : Nat) (hb : b < 12) : tileOK (cfg 12) (g0 2) (g1 2) (g0 b) (g1 b) (bdList 12 2) (bdList 12 b) (cellsOf 2) (Ulist 12 2 b) (Dllist 12 2) = true := by
  match b, hb with
  | 0, _ => exact tile_12_2_0
  | 1, _ => exact tile_12_2_1
  | 2, _ => exact tile_12_2_2
  | 3, _ => exact tile_12_2_3
  | 4, _ => exact tile_12_2_4
  | 5, _ => exact tile_12_2_5
  | 6, _ => exact tile_12_2_6
  | 7, _ => exact tile_12_2_7
  | 8, _ => exact tile_12_2_8
  | 9, _ => exact tile_12_2_9
  | 10, _ => exact tile_12_2_10
  | 11, _ => exact tile_12_2_11
  | n + 12, h => exact absurd h (by omega)

end F271
