import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 6–7 of the rows of group 4 of the block certificate d = 12. -/

namespace F271

theorem tile_12_4_6 : tileOK (cfg 12) (g0 4) (g1 4) (g0 6) (g1 6) (bdList 12 4) (bdList 12 6) (cellsOf 4) (Ulist 12 4 6) (Dllist 12 4) = true := by decide +kernel
theorem tile_12_4_7 : tileOK (cfg 12) (g0 4) (g1 4) (g0 7) (g1 7) (bdList 12 4) (bdList 12 7) (cellsOf 4) (Ulist 12 4 7) (Dllist 12 4) = true := by decide +kernel

end F271
