import Folkman271.Checks.T12_6_0
import Folkman271.Checks.T12_6_1
import Folkman271.Checks.T12_6_2
import Folkman271.Checks.T12_6_3
import Folkman271.Checks.T12_6_4
import Folkman271.Checks.T12_6_5

/-! The tiles and the row bound of the rows of group 6 of the block certificate d = 12. -/

namespace F271

theorem bound_12_6 : boundOK (Ulist 12 6) (Dllist 12 6) = true := by decide +kernel

theorem tiles_12_6 (b : Nat) (hb : b < 12) : tileOK (cfg 12) (g0 6) (g1 6) (g0 b) (g1 b) (bdList 12 6) (bdList 12 b) (cellsOf 6) (Ulist 12 6 b) (Dllist 12 6) = true := by
  match b, hb with
  | 0, _ => exact tile_12_6_0
  | 1, _ => exact tile_12_6_1
  | 2, _ => exact tile_12_6_2
  | 3, _ => exact tile_12_6_3
  | 4, _ => exact tile_12_6_4
  | 5, _ => exact tile_12_6_5
  | 6, _ => exact tile_12_6_6
  | 7, _ => exact tile_12_6_7
  | 8, _ => exact tile_12_6_8
  | 9, _ => exact tile_12_6_9
  | 10, _ => exact tile_12_6_10
  | 11, _ => exact tile_12_6_11
  | n + 12, h => exact absurd h (by omega)

end F271
