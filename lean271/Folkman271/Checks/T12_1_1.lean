import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 2–3 of the rows of group 1 of the block certificate d = 12. -/

namespace F271

theorem tile_12_1_2 : tileOK (cfg 12) (g0 1) (g1 1) (g0 2) (g1 2) (bdList 12 1) (bdList 12 2) (cellsOf 1) (Ulist 12 1 2) (Dllist 12 1) = true := by decide +kernel
theorem tile_12_1_3 : tileOK (cfg 12) (g0 1) (g1 1) (g0 3) (g1 3) (bdList 12 1) (bdList 12 3) (cellsOf 1) (Ulist 12 1 3) (Dllist 12 1) = true := by decide +kernel

end F271
