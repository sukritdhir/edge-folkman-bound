import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 0–1 of the rows of group 9 of the block certificate d = 12. -/

namespace F271

theorem tile_12_9_0 : tileOK (cfg 12) (g0 9) (g1 9) (g0 0) (g1 0) (bdList 12 9) (bdList 12 0) (cellsOf 9) (Ulist 12 9 0) (Dllist 12 9) = true := by decide +kernel
theorem tile_12_9_1 : tileOK (cfg 12) (g0 9) (g1 9) (g0 1) (g1 1) (bdList 12 9) (bdList 12 1) (cellsOf 9) (Ulist 12 9 1) (Dllist 12 9) = true := by decide +kernel

end F271
