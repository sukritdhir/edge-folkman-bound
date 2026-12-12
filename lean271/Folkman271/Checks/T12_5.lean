import Folkman271.Checks.T12_5_0
import Folkman271.Checks.T12_5_1
import Folkman271.Checks.T12_5_2
import Folkman271.Checks.T12_5_3
import Folkman271.Checks.T12_5_4
import Folkman271.Checks.T12_5_5

/-! The tiles and the row bound of the rows of group 5 of the block certificate d = 12. -/

namespace F271

theorem bound_12_5 : boundOK (Ulist 12 5) (Dllist 12 5) = true := by decide +kernel

theorem tiles_12_5 (b : Nat) (hb : b < 12) : tileOK (cfg 12) (g0 5) (g1 5) (g0 b) (g1 b) (bdList 12 5) (bdList 12 b) (cellsOf 5) (Ulist 12 5 b) (Dllist 12 5) = true := by
  match b, hb with
  | 0, _ => exact tile_12_5_0
  | 1, _ => exact tile_12_5_1
  | 2, _ => exact tile_12_5_2
  | 3, _ => exact tile_12_5_3
  | 4, _ => exact tile_12_5_4
  | 5, _ => exact tile_12_5_5
  | 6, _ => exact tile_12_5_6
  | 7, _ => exact tile_12_5_7
  | 8, _ => exact tile_12_5_8
  | 9, _ => exact tile_12_5_9
  | 10, _ => exact tile_12_5_10
  | 11, _ => exact tile_12_5_11
  | n + 12, h => exact absurd h (by omega)

end F271
