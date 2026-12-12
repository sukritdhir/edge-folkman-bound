import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 0–1 of the rows of group 8 of the block certificate d = 12. -/

namespace F271

theorem tile_12_8_0 : tileOK (cfg 12) (g0 8) (g1 8) (g0 0) (g1 0) (bdList 12 8) (bdList 12 0) (cellsOf 8) (Ulist 12 8 0) (Dllist 12 8) = true := by decide +kernel
theorem tile_12_8_1 : tileOK (cfg 12) (g0 8) (g1 8) (g0 1) (g1 1) (bdList 12 8) (bdList 12 1) (cellsOf 8) (Ulist 12 8 1) (Dllist 12 8) = true := by decide +kernel

end F271
