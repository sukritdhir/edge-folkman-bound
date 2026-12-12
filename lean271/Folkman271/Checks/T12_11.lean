import Folkman271.Checks.T12_11_0
import Folkman271.Checks.T12_11_1
import Folkman271.Checks.T12_11_2
import Folkman271.Checks.T12_11_3
import Folkman271.Checks.T12_11_4
import Folkman271.Checks.T12_11_5

/-! The tiles and the row bound of the rows of group 11 of the block certificate d = 12. -/

namespace F271

theorem bound_12_11 : boundOK (Ulist 12 11) (Dllist 12 11) = true := by decide +kernel

theorem tiles_12_11 (b : Nat) (hb : b < 12) : tileOK (cfg 12) (g0 11) (g1 11) (g0 b) (g1 b) (bdList 12 11) (bdList 12 b) (cellsOf 11) (Ulist 12 11 b) (Dllist 12 11) = true := by
  match b, hb with
  | 0, _ => exact tile_12_11_0
  | 1, _ => exact tile_12_11_1
  | 2, _ => exact tile_12_11_2
  | 3, _ => exact tile_12_11_3
  | 4, _ => exact tile_12_11_4
  | 5, _ => exact tile_12_11_5
  | 6, _ => exact tile_12_11_6
  | 7, _ => exact tile_12_11_7
  | 8, _ => exact tile_12_11_8
  | 9, _ => exact tile_12_11_9
  | 10, _ => exact tile_12_11_10
  | 11, _ => exact tile_12_11_11
  | n + 12, h => exact absurd h (by omega)

end F271
