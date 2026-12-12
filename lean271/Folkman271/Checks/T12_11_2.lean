import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 4–5 of the rows of group 11 of the block certificate d = 12. -/

namespace F271

theorem tile_12_11_4 : tileOK (cfg 12) (g0 11) (g1 11) (g0 4) (g1 4) (bdList 12 11) (bdList 12 4) (cellsOf 11) (Ulist 12 11 4) (Dllist 12 11) = true := by decide +kernel
theorem tile_12_11_5 : tileOK (cfg 12) (g0 11) (g1 11) (g0 5) (g1 5) (bdList 12 11) (bdList 12 5) (cellsOf 11) (Ulist 12 11 5) (Dllist 12 11) = true := by decide +kernel

end F271
