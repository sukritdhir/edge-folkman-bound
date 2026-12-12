import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 8–9 of the rows of group 3 of the block certificate d = 12. -/

namespace F271

theorem tile_12_3_8 : tileOK (cfg 12) (g0 3) (g1 3) (g0 8) (g1 8) (bdList 12 3) (bdList 12 8) (cellsOf 3) (Ulist 12 3 8) (Dllist 12 3) = true := by decide +kernel
theorem tile_12_3_9 : tileOK (cfg 12) (g0 3) (g1 3) (g0 9) (g1 9) (bdList 12 3) (bdList 12 9) (cellsOf 3) (Ulist 12 3 9) (Dllist 12 3) = true := by decide +kernel

end F271
