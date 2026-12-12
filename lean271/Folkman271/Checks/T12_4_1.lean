import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 2–3 of the rows of group 4 of the block certificate d = 12. -/

namespace F271

theorem tile_12_4_2 : tileOK (cfg 12) (g0 4) (g1 4) (g0 2) (g1 2) (bdList 12 4) (bdList 12 2) (cellsOf 4) (Ulist 12 4 2) (Dllist 12 4) = true := by decide +kernel
theorem tile_12_4_3 : tileOK (cfg 12) (g0 4) (g1 4) (g0 3) (g1 3) (bdList 12 4) (bdList 12 3) (cellsOf 4) (Ulist 12 4 3) (Dllist 12 4) = true := by decide +kernel

end F271
