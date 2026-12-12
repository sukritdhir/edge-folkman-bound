import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 6–7 of the rows of group 2 of the block certificate d = 12. -/

namespace F271

theorem tile_12_2_6 : tileOK (cfg 12) (g0 2) (g1 2) (g0 6) (g1 6) (bdList 12 2) (bdList 12 6) (cellsOf 2) (Ulist 12 2 6) (Dllist 12 2) = true := by decide +kernel
theorem tile_12_2_7 : tileOK (cfg 12) (g0 2) (g1 2) (g0 7) (g1 7) (bdList 12 2) (bdList 12 7) (cellsOf 2) (Ulist 12 2 7) (Dllist 12 2) = true := by decide +kernel

end F271
