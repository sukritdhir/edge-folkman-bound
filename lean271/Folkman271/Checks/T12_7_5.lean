import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 10–11 of the rows of group 7 of the block certificate d = 12. -/

namespace F271

theorem tile_12_7_10 : tileOK (cfg 12) (g0 7) (g1 7) (g0 10) (g1 10) (bdList 12 7) (bdList 12 10) (cellsOf 7) (Ulist 12 7 10) (Dllist 12 7) = true := by decide +kernel
theorem tile_12_7_11 : tileOK (cfg 12) (g0 7) (g1 7) (g0 11) (g1 11) (bdList 12 7) (bdList 12 11) (cellsOf 7) (Ulist 12 7 11) (Dllist 12 7) = true := by decide +kernel

end F271
