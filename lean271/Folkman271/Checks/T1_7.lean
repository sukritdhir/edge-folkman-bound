import Folkman271.Data.Index

/-! Kernel evaluation of the tiles of the rows of group 7 of the block certificate d = 1. -/

namespace F271

theorem tile_1_7_0 : tileOK (cfg 1) (g0 7) (g1 7) (g0 0) (g1 0) (bdList 1 7) (bdList 1 0) (cellsOf 7) (Ulist 1 7 0) (Dllist 1 7) = true := by decide +kernel
theorem tile_1_7_1 : tileOK (cfg 1) (g0 7) (g1 7) (g0 1) (g1 1) (bdList 1 7) (bdList 1 1) (cellsOf 7) (Ulist 1 7 1) (Dllist 1 7) = true := by decide +kernel
theorem tile_1_7_2 : tileOK (cfg 1) (g0 7) (g1 7) (g0 2) (g1 2) (bdList 1 7) (bdList 1 2) (cellsOf 7) (Ulist 1 7 2) (Dllist 1 7) = true := by decide +kernel
theorem tile_1_7_3 : tileOK (cfg 1) (g0 7) (g1 7) (g0 3) (g1 3) (bdList 1 7) (bdList 1 3) (cellsOf 7) (Ulist 1 7 3) (Dllist 1 7) = true := by decide +kernel
theorem tile_1_7_4 : tileOK (cfg 1) (g0 7) (g1 7) (g0 4) (g1 4) (bdList 1 7) (bdList 1 4) (cellsOf 7) (Ulist 1 7 4) (Dllist 1 7) = true := by decide +kernel
theorem tile_1_7_5 : tileOK (cfg 1) (g0 7) (g1 7) (g0 5) (g1 5) (bdList 1 7) (bdList 1 5) (cellsOf 7) (Ulist 1 7 5) (Dllist 1 7) = true := by decide +kernel
theorem tile_1_7_6 : tileOK (cfg 1) (g0 7) (g1 7) (g0 6) (g1 6) (bdList 1 7) (bdList 1 6) (cellsOf 7) (Ulist 1 7 6) (Dllist 1 7) = true := by decide +kernel
theorem tile_1_7_7 : tileOK (cfg 1) (g0 7) (g1 7) (g0 7) (g1 7) (bdList 1 7) (bdList 1 7) (cellsOf 7) (Ulist 1 7 7) (Dllist 1 7) = true := by decide +kernel
theorem tile_1_7_8 : tileOK (cfg 1) (g0 7) (g1 7) (g0 8) (g1 8) (bdList 1 7) (bdList 1 8) (cellsOf 7) (Ulist 1 7 8) (Dllist 1 7) = true := by decide +kernel
theorem tile_1_7_9 : tileOK (cfg 1) (g0 7) (g1 7) (g0 9) (g1 9) (bdList 1 7) (bdList 1 9) (cellsOf 7) (Ulist 1 7 9) (Dllist 1 7) = true := by decide +kernel
theorem tile_1_7_10 : tileOK (cfg 1) (g0 7) (g1 7) (g0 10) (g1 10) (bdList 1 7) (bdList 1 10) (cellsOf 7) (Ulist 1 7 10) (Dllist 1 7) = true := by decide +kernel
theorem tile_1_7_11 : tileOK (cfg 1) (g0 7) (g1 7) (g0 11) (g1 11) (bdList 1 7) (bdList 1 11) (cellsOf 7) (Ulist 1 7 11) (Dllist 1 7) = true := by decide +kernel

theorem bound_1_7 : boundOK (Ulist 1 7) (Dllist 1 7) = true := by decide +kernel

theorem tiles_1_7 (b : Nat) (hb : b < 12) : tileOK (cfg 1) (g0 7) (g1 7) (g0 b) (g1 b) (bdList 1 7) (bdList 1 b) (cellsOf 7) (Ulist 1 7 b) (Dllist 1 7) = true := by
  match b, hb with
  | 0, _ => exact tile_1_7_0
  | 1, _ => exact tile_1_7_1
  | 2, _ => exact tile_1_7_2
  | 3, _ => exact tile_1_7_3
  | 4, _ => exact tile_1_7_4
  | 5, _ => exact tile_1_7_5
  | 6, _ => exact tile_1_7_6
  | 7, _ => exact tile_1_7_7
  | 8, _ => exact tile_1_7_8
  | 9, _ => exact tile_1_7_9
  | 10, _ => exact tile_1_7_10
  | 11, _ => exact tile_1_7_11
  | n + 12, h => exact absurd h (by omega)

end F271
