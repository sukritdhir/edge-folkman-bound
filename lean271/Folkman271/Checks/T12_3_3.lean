import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 6–7 of the rows of group 3 of the block certificate d = 12. -/

namespace F271

theorem tile_12_3_6 : tileOK (cfg 12) (g0 3) (g1 3) (g0 6) (g1 6) (bdList 12 3) (bdList 12 6) (cellsOf 3) (Ulist 12 3 6) (Dllist 12 3) = true := by decide +kernel
theorem tile_12_3_7 : tileOK (cfg 12) (g0 3) (g1 3) (g0 7) (g1 7) (bdList 12 3) (bdList 12 7) (cellsOf 3) (Ulist 12 3 7) (Dllist 12 3) = true := by decide +kernel

end F271
