import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 6–7 of the rows of group 6 of the block certificate d = 12. -/

namespace F271

theorem tile_12_6_6 : tileOK (cfg 12) (g0 6) (g1 6) (g0 6) (g1 6) (bdList 12 6) (bdList 12 6) (cellsOf 6) (Ulist 12 6 6) (Dllist 12 6) = true := by decide +kernel
theorem tile_12_6_7 : tileOK (cfg 12) (g0 6) (g1 6) (g0 7) (g1 7) (bdList 12 6) (bdList 12 7) (cellsOf 6) (Ulist 12 6 7) (Dllist 12 6) = true := by decide +kernel

end F271
