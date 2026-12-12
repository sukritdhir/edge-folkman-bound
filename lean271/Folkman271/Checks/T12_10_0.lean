import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 0–1 of the rows of group 10 of the block certificate d = 12. -/

namespace F271

theorem tile_12_10_0 : tileOK (cfg 12) (g0 10) (g1 10) (g0 0) (g1 0) (bdList 12 10) (bdList 12 0) (cellsOf 10) (Ulist 12 10 0) (Dllist 12 10) = true := by decide +kernel
theorem tile_12_10_1 : tileOK (cfg 12) (g0 10) (g1 10) (g0 1) (g1 1) (bdList 12 10) (bdList 12 1) (cellsOf 10) (Ulist 12 10 1) (Dllist 12 10) = true := by decide +kernel

end F271
