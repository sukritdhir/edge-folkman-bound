import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 8–9 of the rows of group 6 of the block certificate d = 12. -/

namespace F271

theorem tile_12_6_8 : tileOK (cfg 12) (g0 6) (g1 6) (g0 8) (g1 8) (bdList 12 6) (bdList 12 8) (cellsOf 6) (Ulist 12 6 8) (Dllist 12 6) = true := by decide +kernel
theorem tile_12_6_9 : tileOK (cfg 12) (g0 6) (g1 6) (g0 9) (g1 9) (bdList 12 6) (bdList 12 9) (cellsOf 6) (Ulist 12 6 9) (Dllist 12 6) = true := by decide +kernel

end F271
