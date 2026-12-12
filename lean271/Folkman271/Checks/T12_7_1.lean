import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 2–3 of the rows of group 7 of the block certificate d = 12. -/

namespace F271

theorem tile_12_7_2 : tileOK (cfg 12) (g0 7) (g1 7) (g0 2) (g1 2) (bdList 12 7) (bdList 12 2) (cellsOf 7) (Ulist 12 7 2) (Dllist 12 7) = true := by decide +kernel
theorem tile_12_7_3 : tileOK (cfg 12) (g0 7) (g1 7) (g0 3) (g1 3) (bdList 12 7) (bdList 12 3) (cellsOf 7) (Ulist 12 7 3) (Dllist 12 7) = true := by decide +kernel

end F271
