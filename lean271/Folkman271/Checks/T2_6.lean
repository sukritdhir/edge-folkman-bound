import Folkman271.Data.Index

/-! Kernel evaluation of the tiles of the rows of group 6 of the block certificate d = 2. -/

namespace F271

theorem tile_2_6_0 : tileOK (cfg 2) (g0 6) (g1 6) (g0 0) (g1 0) (bdList 2 6) (bdList 2 0) (cellsOf 6) (Ulist 2 6 0) (Dllist 2 6) = true := by decide +kernel
theorem tile_2_6_1 : tileOK (cfg 2) (g0 6) (g1 6) (g0 1) (g1 1) (bdList 2 6) (bdList 2 1) (cellsOf 6) (Ulist 2 6 1) (Dllist 2 6) = true := by decide +kernel
theorem tile_2_6_2 : tileOK (cfg 2) (g0 6) (g1 6) (g0 2) (g1 2) (bdList 2 6) (bdList 2 2) (cellsOf 6) (Ulist 2 6 2) (Dllist 2 6) = true := by decide +kernel
theorem tile_2_6_3 : tileOK (cfg 2) (g0 6) (g1 6) (g0 3) (g1 3) (bdList 2 6) (bdList 2 3) (cellsOf 6) (Ulist 2 6 3) (Dllist 2 6) = true := by decide +kernel
theorem tile_2_6_4 : tileOK (cfg 2) (g0 6) (g1 6) (g0 4) (g1 4) (bdList 2 6) (bdList 2 4) (cellsOf 6) (Ulist 2 6 4) (Dllist 2 6) = true := by decide +kernel
theorem tile_2_6_5 : tileOK (cfg 2) (g0 6) (g1 6) (g0 5) (g1 5) (bdList 2 6) (bdList 2 5) (cellsOf 6) (Ulist 2 6 5) (Dllist 2 6) = true := by decide +kernel
theorem tile_2_6_6 : tileOK (cfg 2) (g0 6) (g1 6) (g0 6) (g1 6) (bdList 2 6) (bdList 2 6) (cellsOf 6) (Ulist 2 6 6) (Dllist 2 6) = true := by decide +kernel
theorem tile_2_6_7 : tileOK (cfg 2) (g0 6) (g1 6) (g0 7) (g1 7) (bdList 2 6) (bdList 2 7) (cellsOf 6) (Ulist 2 6 7) (Dllist 2 6) = true := by decide +kernel
theorem tile_2_6_8 : tileOK (cfg 2) (g0 6) (g1 6) (g0 8) (g1 8) (bdList 2 6) (bdList 2 8) (cellsOf 6) (Ulist 2 6 8) (Dllist 2 6) = true := by decide +kernel
theorem tile_2_6_9 : tileOK (cfg 2) (g0 6) (g1 6) (g0 9) (g1 9) (bdList 2 6) (bdList 2 9) (cellsOf 6) (Ulist 2 6 9) (Dllist 2 6) = true := by decide +kernel
theorem tile_2_6_10 : tileOK (cfg 2) (g0 6) (g1 6) (g0 10) (g1 10) (bdList 2 6) (bdList 2 10) (cellsOf 6) (Ulist 2 6 10) (Dllist 2 6) = true := by decide +kernel
theorem tile_2_6_11 : tileOK (cfg 2) (g0 6) (g1 6) (g0 11) (g1 11) (bdList 2 6) (bdList 2 11) (cellsOf 6) (Ulist 2 6 11) (Dllist 2 6) = true := by decide +kernel

theorem bound_2_6 : boundOK (Ulist 2 6) (Dllist 2 6) = true := by decide +kernel

theorem tiles_2_6 (b : Nat) (hb : b < 12) : tileOK (cfg 2) (g0 6) (g1 6) (g0 b) (g1 b) (bdList 2 6) (bdList 2 b) (cellsOf 6) (Ulist 2 6 b) (Dllist 2 6) = true := by
  match b, hb with
  | 0, _ => exact tile_2_6_0
  | 1, _ => exact tile_2_6_1
  | 2, _ => exact tile_2_6_2
  | 3, _ => exact tile_2_6_3
  | 4, _ => exact tile_2_6_4
  | 5, _ => exact tile_2_6_5
  | 6, _ => exact tile_2_6_6
  | 7, _ => exact tile_2_6_7
  | 8, _ => exact tile_2_6_8
  | 9, _ => exact tile_2_6_9
  | 10, _ => exact tile_2_6_10
  | 11, _ => exact tile_2_6_11
  | n + 12, h => exact absurd h (by omega)

end F271
