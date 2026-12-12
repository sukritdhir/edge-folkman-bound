import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 4–5 of the rows of group 10 of the block certificate d = 12. -/

namespace F271

theorem tile_12_10_4 : tileOK (cfg 12) (g0 10) (g1 10) (g0 4) (g1 4) (bdList 12 10) (bdList 12 4) (cellsOf 10) (Ulist 12 10 4) (Dllist 12 10) = true := by decide +kernel
theorem tile_12_10_5 : tileOK (cfg 12) (g0 10) (g1 10) (g0 5) (g1 5) (bdList 12 10) (bdList 12 5) (cellsOf 10) (Ulist 12 10 5) (Dllist 12 10) = true := by decide +kernel

end F271
