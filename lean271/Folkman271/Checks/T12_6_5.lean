import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 10–11 of the rows of group 6 of the block certificate d = 12. -/

namespace F271

theorem tile_12_6_10 : tileOK (cfg 12) (g0 6) (g1 6) (g0 10) (g1 10) (bdList 12 6) (bdList 12 10) (cellsOf 6) (Ulist 12 6 10) (Dllist 12 6) = true := by decide +kernel
theorem tile_12_6_11 : tileOK (cfg 12) (g0 6) (g1 6) (g0 11) (g1 11) (bdList 12 6) (bdList 12 11) (cellsOf 6) (Ulist 12 6 11) (Dllist 12 6) = true := by decide +kernel

end F271
