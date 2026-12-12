import Folkman271.Checks.T12_0_0
import Folkman271.Checks.T12_0_1
import Folkman271.Checks.T12_0_2
import Folkman271.Checks.T12_0_3
import Folkman271.Checks.T12_0_4
import Folkman271.Checks.T12_0_5

/-! The tiles and the row bound of the rows of group 0 of the block certificate d = 12. -/

namespace F271

theorem bound_12_0 : boundOK (Ulist 12 0) (Dllist 12 0) = true := by decide +kernel

theorem tiles_12_0 (b : Nat) (hb : b < 12) : tileOK (cfg 12) (g0 0) (g1 0) (g0 b) (g1 b) (bdList 12 0) (bdList 12 b) (cellsOf 0) (Ulist 12 0 b) (Dllist 12 0) = true := by
  match b, hb with
  | 0, _ => exact tile_12_0_0
  | 1, _ => exact tile_12_0_1
  | 2, _ => exact tile_12_0_2
  | 3, _ => exact tile_12_0_3
  | 4, _ => exact tile_12_0_4
  | 5, _ => exact tile_12_0_5
  | 6, _ => exact tile_12_0_6
  | 7, _ => exact tile_12_0_7
  | 8, _ => exact tile_12_0_8
  | 9, _ => exact tile_12_0_9
  | 10, _ => exact tile_12_0_10
  | 11, _ => exact tile_12_0_11
  | n + 12, h => exact absurd h (by omega)

end F271
