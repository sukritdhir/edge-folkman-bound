import Folkman271.Data.Index

/-! Kernel evaluation of the tiles of the rows of group 3 of the block certificate d = 6. -/

namespace F271

theorem tile_6_3_0 : tileOK (cfg 6) (g0 3) (g1 3) (g0 0) (g1 0) (bdList 6 3) (bdList 6 0) (cellsOf 3) (Ulist 6 3 0) (Dllist 6 3) = true := by decide +kernel
theorem tile_6_3_1 : tileOK (cfg 6) (g0 3) (g1 3) (g0 1) (g1 1) (bdList 6 3) (bdList 6 1) (cellsOf 3) (Ulist 6 3 1) (Dllist 6 3) = true := by decide +kernel
theorem tile_6_3_2 : tileOK (cfg 6) (g0 3) (g1 3) (g0 2) (g1 2) (bdList 6 3) (bdList 6 2) (cellsOf 3) (Ulist 6 3 2) (Dllist 6 3) = true := by decide +kernel
theorem tile_6_3_3 : tileOK (cfg 6) (g0 3) (g1 3) (g0 3) (g1 3) (bdList 6 3) (bdList 6 3) (cellsOf 3) (Ulist 6 3 3) (Dllist 6 3) = true := by decide +kernel
theorem tile_6_3_4 : tileOK (cfg 6) (g0 3) (g1 3) (g0 4) (g1 4) (bdList 6 3) (bdList 6 4) (cellsOf 3) (Ulist 6 3 4) (Dllist 6 3) = true := by decide +kernel
theorem tile_6_3_5 : tileOK (cfg 6) (g0 3) (g1 3) (g0 5) (g1 5) (bdList 6 3) (bdList 6 5) (cellsOf 3) (Ulist 6 3 5) (Dllist 6 3) = true := by decide +kernel
theorem tile_6_3_6 : tileOK (cfg 6) (g0 3) (g1 3) (g0 6) (g1 6) (bdList 6 3) (bdList 6 6) (cellsOf 3) (Ulist 6 3 6) (Dllist 6 3) = true := by decide +kernel
theorem tile_6_3_7 : tileOK (cfg 6) (g0 3) (g1 3) (g0 7) (g1 7) (bdList 6 3) (bdList 6 7) (cellsOf 3) (Ulist 6 3 7) (Dllist 6 3) = true := by decide +kernel
theorem tile_6_3_8 : tileOK (cfg 6) (g0 3) (g1 3) (g0 8) (g1 8) (bdList 6 3) (bdList 6 8) (cellsOf 3) (Ulist 6 3 8) (Dllist 6 3) = true := by decide +kernel
theorem tile_6_3_9 : tileOK (cfg 6) (g0 3) (g1 3) (g0 9) (g1 9) (bdList 6 3) (bdList 6 9) (cellsOf 3) (Ulist 6 3 9) (Dllist 6 3) = true := by decide +kernel
theorem tile_6_3_10 : tileOK (cfg 6) (g0 3) (g1 3) (g0 10) (g1 10) (bdList 6 3) (bdList 6 10) (cellsOf 3) (Ulist 6 3 10) (Dllist 6 3) = true := by decide +kernel
theorem tile_6_3_11 : tileOK (cfg 6) (g0 3) (g1 3) (g0 11) (g1 11) (bdList 6 3) (bdList 6 11) (cellsOf 3) (Ulist 6 3 11) (Dllist 6 3) = true := by decide +kernel

theorem bound_6_3 : boundOK (Ulist 6 3) (Dllist 6 3) = true := by decide +kernel

theorem tiles_6_3 (b : Nat) (hb : b < 12) : tileOK (cfg 6) (g0 3) (g1 3) (g0 b) (g1 b) (bdList 6 3) (bdList 6 b) (cellsOf 3) (Ulist 6 3 b) (Dllist 6 3) = true := by
  match b, hb with
  | 0, _ => exact tile_6_3_0
  | 1, _ => exact tile_6_3_1
  | 2, _ => exact tile_6_3_2
  | 3, _ => exact tile_6_3_3
  | 4, _ => exact tile_6_3_4
  | 5, _ => exact tile_6_3_5
  | 6, _ => exact tile_6_3_6
  | 7, _ => exact tile_6_3_7
  | 8, _ => exact tile_6_3_8
  | 9, _ => exact tile_6_3_9
  | 10, _ => exact tile_6_3_10
  | 11, _ => exact tile_6_3_11
  | n + 12, h => exact absurd h (by omega)

end F271
