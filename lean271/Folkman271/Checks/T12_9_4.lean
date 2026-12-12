import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 8–9 of the rows of group 9 of the block certificate d = 12. -/

namespace F271

theorem tile_12_9_8 : tileOK (cfg 12) (g0 9) (g1 9) (g0 8) (g1 8) (bdList 12 9) (bdList 12 8) (cellsOf 9) (Ulist 12 9 8) (Dllist 12 9) = true := by decide +kernel
theorem tile_12_9_9 : tileOK (cfg 12) (g0 9) (g1 9) (g0 9) (g1 9) (bdList 12 9) (bdList 12 9) (cellsOf 9) (Ulist 12 9 9) (Dllist 12 9) = true := by decide +kernel

end F271
