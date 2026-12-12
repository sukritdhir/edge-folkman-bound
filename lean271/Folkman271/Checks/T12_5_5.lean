import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 10–11 of the rows of group 5 of the block certificate d = 12. -/

namespace F271

theorem tile_12_5_10 : tileOK (cfg 12) (g0 5) (g1 5) (g0 10) (g1 10) (bdList 12 5) (bdList 12 10) (cellsOf 5) (Ulist 12 5 10) (Dllist 12 5) = true := by decide +kernel
theorem tile_12_5_11 : tileOK (cfg 12) (g0 5) (g1 5) (g0 11) (g1 11) (bdList 12 5) (bdList 12 11) (cellsOf 5) (Ulist 12 5 11) (Dllist 12 5) = true := by decide +kernel

end F271
