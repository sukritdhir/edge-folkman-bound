import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 8–9 of the rows of group 10 of the block certificate d = 12. -/

namespace F271

theorem tile_12_10_8 : tileOK (cfg 12) (g0 10) (g1 10) (g0 8) (g1 8) (bdList 12 10) (bdList 12 8) (cellsOf 10) (Ulist 12 10 8) (Dllist 12 10) = true := by decide +kernel
theorem tile_12_10_9 : tileOK (cfg 12) (g0 10) (g1 10) (g0 9) (g1 9) (bdList 12 10) (bdList 12 9) (cellsOf 10) (Ulist 12 10 9) (Dllist 12 10) = true := by decide +kernel

end F271
