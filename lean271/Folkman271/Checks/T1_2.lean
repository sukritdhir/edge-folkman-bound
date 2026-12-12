import Folkman271.Data.Index

/-! Kernel evaluation of the tiles of the rows of group 2 of the block certificate d = 1. -/

namespace F271

theorem tile_1_2_0 : tileOK (cfg 1) (g0 2) (g1 2) (g0 0) (g1 0) (bdList 1 2) (bdList 1 0) (cellsOf 2) (Ulist 1 2 0) (Dllist 1 2) = true := by decide +kernel
theorem tile_1_2_1 : tileOK (cfg 1) (g0 2) (g1 2) (g0 1) (g1 1) (bdList 1 2) (bdList 1 1) (cellsOf 2) (Ulist 1 2 1) (Dllist 1 2) = true := by decide +kernel
theorem tile_1_2_2 : tileOK (cfg 1) (g0 2) (g1 2) (g0 2) (g1 2) (bdList 1 2) (bdList 1 2) (cellsOf 2) (Ulist 1 2 2) (Dllist 1 2) = true := by decide +kernel
theorem tile_1_2_3 : tileOK (cfg 1) (g0 2) (g1 2) (g0 3) (g1 3) (bdList 1 2) (bdList 1 3) (cellsOf 2) (Ulist 1 2 3) (Dllist 1 2) = true := by decide +kernel
theorem tile_1_2_4 : tileOK (cfg 1) (g0 2) (g1 2) (g0 4) (g1 4) (bdList 1 2) (bdList 1 4) (cellsOf 2) (Ulist 1 2 4) (Dllist 1 2) = true := by decide +kernel
theorem tile_1_2_5 : tileOK (cfg 1) (g0 2) (g1 2) (g0 5) (g1 5) (bdList 1 2) (bdList 1 5) (cellsOf 2) (Ulist 1 2 5) (Dllist 1 2) = true := by decide +kernel
theorem tile_1_2_6 : tileOK (cfg 1) (g0 2) (g1 2) (g0 6) (g1 6) (bdList 1 2) (bdList 1 6) (cellsOf 2) (Ulist 1 2 6) (Dllist 1 2) = true := by decide +kernel
theorem tile_1_2_7 : tileOK (cfg 1) (g0 2) (g1 2) (g0 7) (g1 7) (bdList 1 2) (bdList 1 7) (cellsOf 2) (Ulist 1 2 7) (Dllist 1 2) = true := by decide +kernel
theorem tile_1_2_8 : tileOK (cfg 1) (g0 2) (g1 2) (g0 8) (g1 8) (bdList 1 2) (bdList 1 8) (cellsOf 2) (Ulist 1 2 8) (Dllist 1 2) = true := by decide +kernel
theorem tile_1_2_9 : tileOK (cfg 1) (g0 2) (g1 2) (g0 9) (g1 9) (bdList 1 2) (bdList 1 9) (cellsOf 2) (Ulist 1 2 9) (Dllist 1 2) = true := by decide +kernel
theorem tile_1_2_10 : tileOK (cfg 1) (g0 2) (g1 2) (g0 10) (g1 10) (bdList 1 2) (bdList 1 10) (cellsOf 2) (Ulist 1 2 10) (Dllist 1 2) = true := by decide +kernel
theorem tile_1_2_11 : tileOK (cfg 1) (g0 2) (g1 2) (g0 11) (g1 11) (bdList 1 2) (bdList 1 11) (cellsOf 2) (Ulist 1 2 11) (Dllist 1 2) = true := by decide +kernel

theorem bound_1_2 : boundOK (Ulist 1 2) (Dllist 1 2) = true := by decide +kernel

theorem tiles_1_2 (b : Nat) (hb : b < 12) : tileOK (cfg 1) (g0 2) (g1 2) (g0 b) (g1 b) (bdList 1 2) (bdList 1 b) (cellsOf 2) (Ulist 1 2 b) (Dllist 1 2) = true := by
  match b, hb with
  | 0, _ => exact tile_1_2_0
  | 1, _ => exact tile_1_2_1
  | 2, _ => exact tile_1_2_2
  | 3, _ => exact tile_1_2_3
  | 4, _ => exact tile_1_2_4
  | 5, _ => exact tile_1_2_5
  | 6, _ => exact tile_1_2_6
  | 7, _ => exact tile_1_2_7
  | 8, _ => exact tile_1_2_8
  | 9, _ => exact tile_1_2_9
  | 10, _ => exact tile_1_2_10
  | 11, _ => exact tile_1_2_11
  | n + 12, h => exact absurd h (by omega)

end F271
