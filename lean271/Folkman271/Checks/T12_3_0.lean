import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 0–1 of the rows of group 3 of the block certificate d = 12. -/

namespace F271

theorem tile_12_3_0 : tileOK (cfg 12) (g0 3) (g1 3) (g0 0) (g1 0) (bdList 12 3) (bdList 12 0) (cellsOf 3) (Ulist 12 3 0) (Dllist 12 3) = true := by decide +kernel
theorem tile_12_3_1 : tileOK (cfg 12) (g0 3) (g1 3) (g0 1) (g1 1) (bdList 12 3) (bdList 12 1) (cellsOf 3) (Ulist 12 3 1) (Dllist 12 3) = true := by decide +kernel

end F271
