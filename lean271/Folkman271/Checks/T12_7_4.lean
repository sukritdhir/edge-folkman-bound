import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 8–9 of the rows of group 7 of the block certificate d = 12. -/

namespace F271

theorem tile_12_7_8 : tileOK (cfg 12) (g0 7) (g1 7) (g0 8) (g1 8) (bdList 12 7) (bdList 12 8) (cellsOf 7) (Ulist 12 7 8) (Dllist 12 7) = true := by decide +kernel
theorem tile_12_7_9 : tileOK (cfg 12) (g0 7) (g1 7) (g0 9) (g1 9) (bdList 12 7) (bdList 12 9) (cellsOf 7) (Ulist 12 7 9) (Dllist 12 7) = true := by decide +kernel

end F271
