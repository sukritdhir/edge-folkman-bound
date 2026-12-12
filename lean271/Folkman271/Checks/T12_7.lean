import Folkman271.Checks.T12_7_0
import Folkman271.Checks.T12_7_1
import Folkman271.Checks.T12_7_2
import Folkman271.Checks.T12_7_3
import Folkman271.Checks.T12_7_4
import Folkman271.Checks.T12_7_5

/-! The tiles and the row bound of the rows of group 7 of the block certificate d = 12. -/

namespace F271

theorem bound_12_7 : boundOK (Ulist 12 7) (Dllist 12 7) = true := by decide +kernel

theorem tiles_12_7 (b : Nat) (hb : b < 12) : tileOK (cfg 12) (g0 7) (g1 7) (g0 b) (g1 b) (bdList 12 7) (bdList 12 b) (cellsOf 7) (Ulist 12 7 b) (Dllist 12 7) = true := by
  match b, hb with
  | 0, _ => exact tile_12_7_0
  | 1, _ => exact tile_12_7_1
  | 2, _ => exact tile_12_7_2
  | 3, _ => exact tile_12_7_3
  | 4, _ => exact tile_12_7_4
  | 5, _ => exact tile_12_7_5
  | 6, _ => exact tile_12_7_6
  | 7, _ => exact tile_12_7_7
  | 8, _ => exact tile_12_7_8
  | 9, _ => exact tile_12_7_9
  | 10, _ => exact tile_12_7_10
  | 11, _ => exact tile_12_7_11
  | n + 12, h => exact absurd h (by omega)

end F271
