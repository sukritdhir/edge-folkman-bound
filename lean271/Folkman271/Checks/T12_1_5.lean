import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 10–11 of the rows of group 1 of the block certificate d = 12. -/

namespace F271

theorem tile_12_1_10 : tileOK (cfg 12) (g0 1) (g1 1) (g0 10) (g1 10) (bdList 12 1) (bdList 12 10) (cellsOf 1) (Ulist 12 1 10) (Dllist 12 1) = true := by decide +kernel
theorem tile_12_1_11 : tileOK (cfg 12) (g0 1) (g1 1) (g0 11) (g1 11) (bdList 12 1) (bdList 12 11) (cellsOf 1) (Ulist 12 1 11) (Dllist 12 1) = true := by decide +kernel

end F271
