import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 0–1 of the rows of group 11 of the block certificate d = 12. -/

namespace F271

theorem tile_12_11_0 : tileOK (cfg 12) (g0 11) (g1 11) (g0 0) (g1 0) (bdList 12 11) (bdList 12 0) (cellsOf 11) (Ulist 12 11 0) (Dllist 12 11) = true := by decide +kernel
theorem tile_12_11_1 : tileOK (cfg 12) (g0 11) (g1 11) (g0 1) (g1 1) (bdList 12 11) (bdList 12 1) (cellsOf 11) (Ulist 12 11 1) (Dllist 12 11) = true := by decide +kernel

end F271
