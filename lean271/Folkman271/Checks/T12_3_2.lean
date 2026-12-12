import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 4–5 of the rows of group 3 of the block certificate d = 12. -/

namespace F271

theorem tile_12_3_4 : tileOK (cfg 12) (g0 3) (g1 3) (g0 4) (g1 4) (bdList 12 3) (bdList 12 4) (cellsOf 3) (Ulist 12 3 4) (Dllist 12 3) = true := by decide +kernel
theorem tile_12_3_5 : tileOK (cfg 12) (g0 3) (g1 3) (g0 5) (g1 5) (bdList 12 3) (bdList 12 5) (cellsOf 3) (Ulist 12 3 5) (Dllist 12 3) = true := by decide +kernel

end F271
