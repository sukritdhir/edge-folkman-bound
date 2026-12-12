import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 2–3 of the rows of group 5 of the block certificate d = 12. -/

namespace F271

theorem tile_12_5_2 : tileOK (cfg 12) (g0 5) (g1 5) (g0 2) (g1 2) (bdList 12 5) (bdList 12 2) (cellsOf 5) (Ulist 12 5 2) (Dllist 12 5) = true := by decide +kernel
theorem tile_12_5_3 : tileOK (cfg 12) (g0 5) (g1 5) (g0 3) (g1 3) (bdList 12 5) (bdList 12 3) (cellsOf 5) (Ulist 12 5 3) (Dllist 12 5) = true := by decide +kernel

end F271
