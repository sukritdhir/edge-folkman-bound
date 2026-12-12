import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 0–1 of the rows of group 7 of the block certificate d = 12. -/

namespace F271

theorem tile_12_7_0 : tileOK (cfg 12) (g0 7) (g1 7) (g0 0) (g1 0) (bdList 12 7) (bdList 12 0) (cellsOf 7) (Ulist 12 7 0) (Dllist 12 7) = true := by decide +kernel
theorem tile_12_7_1 : tileOK (cfg 12) (g0 7) (g1 7) (g0 1) (g1 1) (bdList 12 7) (bdList 12 1) (cellsOf 7) (Ulist 12 7 1) (Dllist 12 7) = true := by decide +kernel

end F271
