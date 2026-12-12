import Folkman271.Checks.T12_4_0
import Folkman271.Checks.T12_4_1
import Folkman271.Checks.T12_4_2
import Folkman271.Checks.T12_4_3
import Folkman271.Checks.T12_4_4
import Folkman271.Checks.T12_4_5

/-! The tiles and the row bound of the rows of group 4 of the block certificate d = 12. -/

namespace F271

theorem bound_12_4 : boundOK (Ulist 12 4) (Dllist 12 4) = true := by decide +kernel

theorem tiles_12_4 (b : Nat) (hb : b < 12) : tileOK (cfg 12) (g0 4) (g1 4) (g0 b) (g1 b) (bdList 12 4) (bdList 12 b) (cellsOf 4) (Ulist 12 4 b) (Dllist 12 4) = true := by
  match b, hb with
  | 0, _ => exact tile_12_4_0
  | 1, _ => exact tile_12_4_1
  | 2, _ => exact tile_12_4_2
  | 3, _ => exact tile_12_4_3
  | 4, _ => exact tile_12_4_4
  | 5, _ => exact tile_12_4_5
  | 6, _ => exact tile_12_4_6
  | 7, _ => exact tile_12_4_7
  | 8, _ => exact tile_12_4_8
  | 9, _ => exact tile_12_4_9
  | 10, _ => exact tile_12_4_10
  | 11, _ => exact tile_12_4_11
  | n + 12, h => exact absurd h (by omega)

end F271
