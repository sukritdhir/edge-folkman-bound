import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 0–1 of the rows of group 6 of the block certificate d = 12. -/

namespace F271

theorem tile_12_6_0 : tileOK (cfg 12) (g0 6) (g1 6) (g0 0) (g1 0) (bdList 12 6) (bdList 12 0) (cellsOf 6) (Ulist 12 6 0) (Dllist 12 6) = true := by decide +kernel
theorem tile_12_6_1 : tileOK (cfg 12) (g0 6) (g1 6) (g0 1) (g1 1) (bdList 12 6) (bdList 12 1) (cellsOf 6) (Ulist 12 6 1) (Dllist 12 6) = true := by decide +kernel

end F271
