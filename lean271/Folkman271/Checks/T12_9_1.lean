import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 2–3 of the rows of group 9 of the block certificate d = 12. -/

namespace F271

theorem tile_12_9_2 : tileOK (cfg 12) (g0 9) (g1 9) (g0 2) (g1 2) (bdList 12 9) (bdList 12 2) (cellsOf 9) (Ulist 12 9 2) (Dllist 12 9) = true := by decide +kernel
theorem tile_12_9_3 : tileOK (cfg 12) (g0 9) (g1 9) (g0 3) (g1 3) (bdList 12 9) (bdList 12 3) (cellsOf 9) (Ulist 12 9 3) (Dllist 12 9) = true := by decide +kernel

end F271
