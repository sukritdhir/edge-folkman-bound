import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 4–5 of the rows of group 6 of the block certificate d = 12. -/

namespace F271

theorem tile_12_6_4 : tileOK (cfg 12) (g0 6) (g1 6) (g0 4) (g1 4) (bdList 12 6) (bdList 12 4) (cellsOf 6) (Ulist 12 6 4) (Dllist 12 6) = true := by decide +kernel
theorem tile_12_6_5 : tileOK (cfg 12) (g0 6) (g1 6) (g0 5) (g1 5) (bdList 12 6) (bdList 12 5) (cellsOf 6) (Ulist 12 6 5) (Dllist 12 6) = true := by decide +kernel

end F271
