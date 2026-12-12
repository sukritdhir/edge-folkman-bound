import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 10–11 of the rows of group 3 of the block certificate d = 12. -/

namespace F271

theorem tile_12_3_10 : tileOK (cfg 12) (g0 3) (g1 3) (g0 10) (g1 10) (bdList 12 3) (bdList 12 10) (cellsOf 3) (Ulist 12 3 10) (Dllist 12 3) = true := by decide +kernel
theorem tile_12_3_11 : tileOK (cfg 12) (g0 3) (g1 3) (g0 11) (g1 11) (bdList 12 3) (bdList 12 11) (cellsOf 3) (Ulist 12 3 11) (Dllist 12 3) = true := by decide +kernel

end F271
