import Folkman271.Checks.T12_10_0
import Folkman271.Checks.T12_10_1
import Folkman271.Checks.T12_10_2
import Folkman271.Checks.T12_10_3
import Folkman271.Checks.T12_10_4
import Folkman271.Checks.T12_10_5

/-! The tiles and the row bound of the rows of group 10 of the block certificate d = 12. -/

namespace F271

theorem bound_12_10 : boundOK (Ulist 12 10) (Dllist 12 10) = true := by decide +kernel

theorem tiles_12_10 (b : Nat) (hb : b < 12) : tileOK (cfg 12) (g0 10) (g1 10) (g0 b) (g1 b) (bdList 12 10) (bdList 12 b) (cellsOf 10) (Ulist 12 10 b) (Dllist 12 10) = true := by
  match b, hb with
  | 0, _ => exact tile_12_10_0
  | 1, _ => exact tile_12_10_1
  | 2, _ => exact tile_12_10_2
  | 3, _ => exact tile_12_10_3
  | 4, _ => exact tile_12_10_4
  | 5, _ => exact tile_12_10_5
  | 6, _ => exact tile_12_10_6
  | 7, _ => exact tile_12_10_7
  | 8, _ => exact tile_12_10_8
  | 9, _ => exact tile_12_10_9
  | 10, _ => exact tile_12_10_10
  | 11, _ => exact tile_12_10_11
  | n + 12, h => exact absurd h (by omega)

end F271
