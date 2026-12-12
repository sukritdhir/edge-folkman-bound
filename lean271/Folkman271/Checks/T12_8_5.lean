import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 10–11 of the rows of group 8 of the block certificate d = 12. -/

namespace F271

theorem tile_12_8_10 : tileOK (cfg 12) (g0 8) (g1 8) (g0 10) (g1 10) (bdList 12 8) (bdList 12 10) (cellsOf 8) (Ulist 12 8 10) (Dllist 12 8) = true := by decide +kernel
theorem tile_12_8_11 : tileOK (cfg 12) (g0 8) (g1 8) (g0 11) (g1 11) (bdList 12 8) (bdList 12 11) (cellsOf 8) (Ulist 12 8 11) (Dllist 12 8) = true := by decide +kernel

end F271
