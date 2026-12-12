import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 10–11 of the rows of group 0 of the block certificate d = 12. -/

namespace F271

theorem tile_12_0_10 : tileOK (cfg 12) (g0 0) (g1 0) (g0 10) (g1 10) (bdList 12 0) (bdList 12 10) (cellsOf 0) (Ulist 12 0 10) (Dllist 12 0) = true := by decide +kernel
theorem tile_12_0_11 : tileOK (cfg 12) (g0 0) (g1 0) (g0 11) (g1 11) (bdList 12 0) (bdList 12 11) (cellsOf 0) (Ulist 12 0 11) (Dllist 12 0) = true := by decide +kernel

end F271
