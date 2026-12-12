import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 8–9 of the rows of group 5 of the block certificate d = 12. -/

namespace F271

theorem tile_12_5_8 : tileOK (cfg 12) (g0 5) (g1 5) (g0 8) (g1 8) (bdList 12 5) (bdList 12 8) (cellsOf 5) (Ulist 12 5 8) (Dllist 12 5) = true := by decide +kernel
theorem tile_12_5_9 : tileOK (cfg 12) (g0 5) (g1 5) (g0 9) (g1 9) (bdList 12 5) (bdList 12 9) (cellsOf 5) (Ulist 12 5 9) (Dllist 12 5) = true := by decide +kernel

end F271
