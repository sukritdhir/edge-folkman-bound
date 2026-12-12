import Folkman271.Data.Index

/-! Kernel evaluation of the tiles of the rows of group 2 of the block certificate d = 6. -/

namespace F271

theorem tile_6_2_0 : tileOK (cfg 6) (g0 2) (g1 2) (g0 0) (g1 0) (bdList 6 2) (bdList 6 0) (cellsOf 2) (Ulist 6 2 0) (Dllist 6 2) = true := by decide +kernel
theorem tile_6_2_1 : tileOK (cfg 6) (g0 2) (g1 2) (g0 1) (g1 1) (bdList 6 2) (bdList 6 1) (cellsOf 2) (Ulist 6 2 1) (Dllist 6 2) = true := by decide +kernel
theorem tile_6_2_2 : tileOK (cfg 6) (g0 2) (g1 2) (g0 2) (g1 2) (bdList 6 2) (bdList 6 2) (cellsOf 2) (Ulist 6 2 2) (Dllist 6 2) = true := by decide +kernel
theorem tile_6_2_3 : tileOK (cfg 6) (g0 2) (g1 2) (g0 3) (g1 3) (bdList 6 2) (bdList 6 3) (cellsOf 2) (Ulist 6 2 3) (Dllist 6 2) = true := by decide +kernel
theorem tile_6_2_4 : tileOK (cfg 6) (g0 2) (g1 2) (g0 4) (g1 4) (bdList 6 2) (bdList 6 4) (cellsOf 2) (Ulist 6 2 4) (Dllist 6 2) = true := by decide +kernel
theorem tile_6_2_5 : tileOK (cfg 6) (g0 2) (g1 2) (g0 5) (g1 5) (bdList 6 2) (bdList 6 5) (cellsOf 2) (Ulist 6 2 5) (Dllist 6 2) = true := by decide +kernel
theorem tile_6_2_6 : tileOK (cfg 6) (g0 2) (g1 2) (g0 6) (g1 6) (bdList 6 2) (bdList 6 6) (cellsOf 2) (Ulist 6 2 6) (Dllist 6 2) = true := by decide +kernel
theorem tile_6_2_7 : tileOK (cfg 6) (g0 2) (g1 2) (g0 7) (g1 7) (bdList 6 2) (bdList 6 7) (cellsOf 2) (Ulist 6 2 7) (Dllist 6 2) = true := by decide +kernel
theorem tile_6_2_8 : tileOK (cfg 6) (g0 2) (g1 2) (g0 8) (g1 8) (bdList 6 2) (bdList 6 8) (cellsOf 2) (Ulist 6 2 8) (Dllist 6 2) = true := by decide +kernel
theorem tile_6_2_9 : tileOK (cfg 6) (g0 2) (g1 2) (g0 9) (g1 9) (bdList 6 2) (bdList 6 9) (cellsOf 2) (Ulist 6 2 9) (Dllist 6 2) = true := by decide +kernel
theorem tile_6_2_10 : tileOK (cfg 6) (g0 2) (g1 2) (g0 10) (g1 10) (bdList 6 2) (bdList 6 10) (cellsOf 2) (Ulist 6 2 10) (Dllist 6 2) = true := by decide +kernel
theorem tile_6_2_11 : tileOK (cfg 6) (g0 2) (g1 2) (g0 11) (g1 11) (bdList 6 2) (bdList 6 11) (cellsOf 2) (Ulist 6 2 11) (Dllist 6 2) = true := by decide +kernel

theorem bound_6_2 : boundOK (Ulist 6 2) (Dllist 6 2) = true := by decide +kernel

theorem tiles_6_2 (b : Nat) (hb : b < 12) : tileOK (cfg 6) (g0 2) (g1 2) (g0 b) (g1 b) (bdList 6 2) (bdList 6 b) (cellsOf 2) (Ulist 6 2 b) (Dllist 6 2) = true := by
  match b, hb with
  | 0, _ => exact tile_6_2_0
  | 1, _ => exact tile_6_2_1
  | 2, _ => exact tile_6_2_2
  | 3, _ => exact tile_6_2_3
  | 4, _ => exact tile_6_2_4
  | 5, _ => exact tile_6_2_5
  | 6, _ => exact tile_6_2_6
  | 7, _ => exact tile_6_2_7
  | 8, _ => exact tile_6_2_8
  | 9, _ => exact tile_6_2_9
  | 10, _ => exact tile_6_2_10
  | 11, _ => exact tile_6_2_11
  | n + 12, h => exact absurd h (by omega)

end F271
