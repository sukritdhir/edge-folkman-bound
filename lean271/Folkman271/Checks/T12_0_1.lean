import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 2–3 of the rows of group 0 of the block certificate d = 12. -/

namespace F271

theorem tile_12_0_2 : tileOK (cfg 12) (g0 0) (g1 0) (g0 2) (g1 2) (bdList 12 0) (bdList 12 2) (cellsOf 0) (Ulist 12 0 2) (Dllist 12 0) = true := by decide +kernel
theorem tile_12_0_3 : tileOK (cfg 12) (g0 0) (g1 0) (g0 3) (g1 3) (bdList 12 0) (bdList 12 3) (cellsOf 0) (Ulist 12 0 3) (Dllist 12 0) = true := by decide +kernel

end F271
