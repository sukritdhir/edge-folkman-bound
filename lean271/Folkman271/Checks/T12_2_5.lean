import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 10–11 of the rows of group 2 of the block certificate d = 12. -/

namespace F271

theorem tile_12_2_10 : tileOK (cfg 12) (g0 2) (g1 2) (g0 10) (g1 10) (bdList 12 2) (bdList 12 10) (cellsOf 2) (Ulist 12 2 10) (Dllist 12 2) = true := by decide +kernel
theorem tile_12_2_11 : tileOK (cfg 12) (g0 2) (g1 2) (g0 11) (g1 11) (bdList 12 2) (bdList 12 11) (cellsOf 2) (Ulist 12 2 11) (Dllist 12 2) = true := by decide +kernel

end F271
