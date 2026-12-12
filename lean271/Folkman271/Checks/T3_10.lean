import Folkman271.Data.Index

/-! Kernel evaluation of the tiles of the rows of group 10 of the block certificate d = 3. -/

namespace F271

theorem tile_3_10_0 : tileOK (cfg 3) (g0 10) (g1 10) (g0 0) (g1 0) (bdList 3 10) (bdList 3 0) (cellsOf 10) (Ulist 3 10 0) (Dllist 3 10) = true := by decide +kernel
theorem tile_3_10_1 : tileOK (cfg 3) (g0 10) (g1 10) (g0 1) (g1 1) (bdList 3 10) (bdList 3 1) (cellsOf 10) (Ulist 3 10 1) (Dllist 3 10) = true := by decide +kernel
theorem tile_3_10_2 : tileOK (cfg 3) (g0 10) (g1 10) (g0 2) (g1 2) (bdList 3 10) (bdList 3 2) (cellsOf 10) (Ulist 3 10 2) (Dllist 3 10) = true := by decide +kernel
theorem tile_3_10_3 : tileOK (cfg 3) (g0 10) (g1 10) (g0 3) (g1 3) (bdList 3 10) (bdList 3 3) (cellsOf 10) (Ulist 3 10 3) (Dllist 3 10) = true := by decide +kernel
theorem tile_3_10_4 : tileOK (cfg 3) (g0 10) (g1 10) (g0 4) (g1 4) (bdList 3 10) (bdList 3 4) (cellsOf 10) (Ulist 3 10 4) (Dllist 3 10) = true := by decide +kernel
theorem tile_3_10_5 : tileOK (cfg 3) (g0 10) (g1 10) (g0 5) (g1 5) (bdList 3 10) (bdList 3 5) (cellsOf 10) (Ulist 3 10 5) (Dllist 3 10) = true := by decide +kernel
theorem tile_3_10_6 : tileOK (cfg 3) (g0 10) (g1 10) (g0 6) (g1 6) (bdList 3 10) (bdList 3 6) (cellsOf 10) (Ulist 3 10 6) (Dllist 3 10) = true := by decide +kernel
theorem tile_3_10_7 : tileOK (cfg 3) (g0 10) (g1 10) (g0 7) (g1 7) (bdList 3 10) (bdList 3 7) (cellsOf 10) (Ulist 3 10 7) (Dllist 3 10) = true := by decide +kernel
theorem tile_3_10_8 : tileOK (cfg 3) (g0 10) (g1 10) (g0 8) (g1 8) (bdList 3 10) (bdList 3 8) (cellsOf 10) (Ulist 3 10 8) (Dllist 3 10) = true := by decide +kernel
theorem tile_3_10_9 : tileOK (cfg 3) (g0 10) (g1 10) (g0 9) (g1 9) (bdList 3 10) (bdList 3 9) (cellsOf 10) (Ulist 3 10 9) (Dllist 3 10) = true := by decide +kernel
theorem tile_3_10_10 : tileOK (cfg 3) (g0 10) (g1 10) (g0 10) (g1 10) (bdList 3 10) (bdList 3 10) (cellsOf 10) (Ulist 3 10 10) (Dllist 3 10) = true := by decide +kernel
theorem tile_3_10_11 : tileOK (cfg 3) (g0 10) (g1 10) (g0 11) (g1 11) (bdList 3 10) (bdList 3 11) (cellsOf 10) (Ulist 3 10 11) (Dllist 3 10) = true := by decide +kernel

theorem bound_3_10 : boundOK (Ulist 3 10) (Dllist 3 10) = true := by decide +kernel

theorem tiles_3_10 (b : Nat) (hb : b < 12) : tileOK (cfg 3) (g0 10) (g1 10) (g0 b) (g1 b) (bdList 3 10) (bdList 3 b) (cellsOf 10) (Ulist 3 10 b) (Dllist 3 10) = true := by
  match b, hb with
  | 0, _ => exact tile_3_10_0
  | 1, _ => exact tile_3_10_1
  | 2, _ => exact tile_3_10_2
  | 3, _ => exact tile_3_10_3
  | 4, _ => exact tile_3_10_4
  | 5, _ => exact tile_3_10_5
  | 6, _ => exact tile_3_10_6
  | 7, _ => exact tile_3_10_7
  | 8, _ => exact tile_3_10_8
  | 9, _ => exact tile_3_10_9
  | 10, _ => exact tile_3_10_10
  | 11, _ => exact tile_3_10_11
  | n + 12, h => exact absurd h (by omega)

end F271
