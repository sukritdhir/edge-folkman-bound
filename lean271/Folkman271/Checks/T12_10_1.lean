import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 2–3 of the rows of group 10 of the block certificate d = 12. -/

namespace F271

theorem tile_12_10_2 : tileOK (cfg 12) (g0 10) (g1 10) (g0 2) (g1 2) (bdList 12 10) (bdList 12 2) (cellsOf 10) (Ulist 12 10 2) (Dllist 12 10) = true := by decide +kernel
theorem tile_12_10_3 : tileOK (cfg 12) (g0 10) (g1 10) (g0 3) (g1 3) (bdList 12 10) (bdList 12 3) (cellsOf 10) (Ulist 12 10 3) (Dllist 12 10) = true := by decide +kernel

end F271
