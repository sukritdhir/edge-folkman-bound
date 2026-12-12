import Folkman271.Data.Index

/-! Kernel evaluation of the tiles of the rows of group 5 of the block certificate d = 1. -/

namespace F271

theorem tile_1_5_0 : tileOK (cfg 1) (g0 5) (g1 5) (g0 0) (g1 0) (bdList 1 5) (bdList 1 0) (cellsOf 5) (Ulist 1 5 0) (Dllist 1 5) = true := by decide +kernel
theorem tile_1_5_1 : tileOK (cfg 1) (g0 5) (g1 5) (g0 1) (g1 1) (bdList 1 5) (bdList 1 1) (cellsOf 5) (Ulist 1 5 1) (Dllist 1 5) = true := by decide +kernel
theorem tile_1_5_2 : tileOK (cfg 1) (g0 5) (g1 5) (g0 2) (g1 2) (bdList 1 5) (bdList 1 2) (cellsOf 5) (Ulist 1 5 2) (Dllist 1 5) = true := by decide +kernel
theorem tile_1_5_3 : tileOK (cfg 1) (g0 5) (g1 5) (g0 3) (g1 3) (bdList 1 5) (bdList 1 3) (cellsOf 5) (Ulist 1 5 3) (Dllist 1 5) = true := by decide +kernel
theorem tile_1_5_4 : tileOK (cfg 1) (g0 5) (g1 5) (g0 4) (g1 4) (bdList 1 5) (bdList 1 4) (cellsOf 5) (Ulist 1 5 4) (Dllist 1 5) = true := by decide +kernel
theorem tile_1_5_5 : tileOK (cfg 1) (g0 5) (g1 5) (g0 5) (g1 5) (bdList 1 5) (bdList 1 5) (cellsOf 5) (Ulist 1 5 5) (Dllist 1 5) = true := by decide +kernel
theorem tile_1_5_6 : tileOK (cfg 1) (g0 5) (g1 5) (g0 6) (g1 6) (bdList 1 5) (bdList 1 6) (cellsOf 5) (Ulist 1 5 6) (Dllist 1 5) = true := by decide +kernel
theorem tile_1_5_7 : tileOK (cfg 1) (g0 5) (g1 5) (g0 7) (g1 7) (bdList 1 5) (bdList 1 7) (cellsOf 5) (Ulist 1 5 7) (Dllist 1 5) = true := by decide +kernel
theorem tile_1_5_8 : tileOK (cfg 1) (g0 5) (g1 5) (g0 8) (g1 8) (bdList 1 5) (bdList 1 8) (cellsOf 5) (Ulist 1 5 8) (Dllist 1 5) = true := by decide +kernel
theorem tile_1_5_9 : tileOK (cfg 1) (g0 5) (g1 5) (g0 9) (g1 9) (bdList 1 5) (bdList 1 9) (cellsOf 5) (Ulist 1 5 9) (Dllist 1 5) = true := by decide +kernel
theorem tile_1_5_10 : tileOK (cfg 1) (g0 5) (g1 5) (g0 10) (g1 10) (bdList 1 5) (bdList 1 10) (cellsOf 5) (Ulist 1 5 10) (Dllist 1 5) = true := by decide +kernel
theorem tile_1_5_11 : tileOK (cfg 1) (g0 5) (g1 5) (g0 11) (g1 11) (bdList 1 5) (bdList 1 11) (cellsOf 5) (Ulist 1 5 11) (Dllist 1 5) = true := by decide +kernel

theorem bound_1_5 : boundOK (Ulist 1 5) (Dllist 1 5) = true := by decide +kernel

theorem tiles_1_5 (b : Nat) (hb : b < 12) : tileOK (cfg 1) (g0 5) (g1 5) (g0 b) (g1 b) (bdList 1 5) (bdList 1 b) (cellsOf 5) (Ulist 1 5 b) (Dllist 1 5) = true := by
  match b, hb with
  | 0, _ => exact tile_1_5_0
  | 1, _ => exact tile_1_5_1
  | 2, _ => exact tile_1_5_2
  | 3, _ => exact tile_1_5_3
  | 4, _ => exact tile_1_5_4
  | 5, _ => exact tile_1_5_5
  | 6, _ => exact tile_1_5_6
  | 7, _ => exact tile_1_5_7
  | 8, _ => exact tile_1_5_8
  | 9, _ => exact tile_1_5_9
  | 10, _ => exact tile_1_5_10
  | 11, _ => exact tile_1_5_11
  | n + 12, h => exact absurd h (by omega)

end F271
