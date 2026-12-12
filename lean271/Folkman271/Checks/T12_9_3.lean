import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 6–7 of the rows of group 9 of the block certificate d = 12. -/

namespace F271

theorem tile_12_9_6 : tileOK (cfg 12) (g0 9) (g1 9) (g0 6) (g1 6) (bdList 12 9) (bdList 12 6) (cellsOf 9) (Ulist 12 9 6) (Dllist 12 9) = true := by decide +kernel
theorem tile_12_9_7 : tileOK (cfg 12) (g0 9) (g1 9) (g0 7) (g1 7) (bdList 12 9) (bdList 12 7) (cellsOf 9) (Ulist 12 9 7) (Dllist 12 9) = true := by decide +kernel

end F271
