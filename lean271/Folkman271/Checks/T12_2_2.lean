import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 4–5 of the rows of group 2 of the block certificate d = 12. -/

namespace F271

theorem tile_12_2_4 : tileOK (cfg 12) (g0 2) (g1 2) (g0 4) (g1 4) (bdList 12 2) (bdList 12 4) (cellsOf 2) (Ulist 12 2 4) (Dllist 12 2) = true := by decide +kernel
theorem tile_12_2_5 : tileOK (cfg 12) (g0 2) (g1 2) (g0 5) (g1 5) (bdList 12 2) (bdList 12 5) (cellsOf 2) (Ulist 12 2 5) (Dllist 12 2) = true := by decide +kernel

end F271
