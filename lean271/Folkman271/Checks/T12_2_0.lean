import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 0–1 of the rows of group 2 of the block certificate d = 12. -/

namespace F271

theorem tile_12_2_0 : tileOK (cfg 12) (g0 2) (g1 2) (g0 0) (g1 0) (bdList 12 2) (bdList 12 0) (cellsOf 2) (Ulist 12 2 0) (Dllist 12 2) = true := by decide +kernel
theorem tile_12_2_1 : tileOK (cfg 12) (g0 2) (g1 2) (g0 1) (g1 1) (bdList 12 2) (bdList 12 1) (cellsOf 2) (Ulist 12 2 1) (Dllist 12 2) = true := by decide +kernel

end F271
