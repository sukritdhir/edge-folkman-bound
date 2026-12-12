import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 8–9 of the rows of group 4 of the block certificate d = 12. -/

namespace F271

theorem tile_12_4_8 : tileOK (cfg 12) (g0 4) (g1 4) (g0 8) (g1 8) (bdList 12 4) (bdList 12 8) (cellsOf 4) (Ulist 12 4 8) (Dllist 12 4) = true := by decide +kernel
theorem tile_12_4_9 : tileOK (cfg 12) (g0 4) (g1 4) (g0 9) (g1 9) (bdList 12 4) (bdList 12 9) (cellsOf 4) (Ulist 12 4 9) (Dllist 12 4) = true := by decide +kernel

end F271
