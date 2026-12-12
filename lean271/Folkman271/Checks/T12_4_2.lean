import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 4–5 of the rows of group 4 of the block certificate d = 12. -/

namespace F271

theorem tile_12_4_4 : tileOK (cfg 12) (g0 4) (g1 4) (g0 4) (g1 4) (bdList 12 4) (bdList 12 4) (cellsOf 4) (Ulist 12 4 4) (Dllist 12 4) = true := by decide +kernel
theorem tile_12_4_5 : tileOK (cfg 12) (g0 4) (g1 4) (g0 5) (g1 5) (bdList 12 4) (bdList 12 5) (cellsOf 4) (Ulist 12 4 5) (Dllist 12 4) = true := by decide +kernel

end F271
