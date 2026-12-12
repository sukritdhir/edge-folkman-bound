import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 0–1 of the rows of group 4 of the block certificate d = 12. -/

namespace F271

theorem tile_12_4_0 : tileOK (cfg 12) (g0 4) (g1 4) (g0 0) (g1 0) (bdList 12 4) (bdList 12 0) (cellsOf 4) (Ulist 12 4 0) (Dllist 12 4) = true := by decide +kernel
theorem tile_12_4_1 : tileOK (cfg 12) (g0 4) (g1 4) (g0 1) (g1 1) (bdList 12 4) (bdList 12 1) (cellsOf 4) (Ulist 12 4 1) (Dllist 12 4) = true := by decide +kernel

end F271
