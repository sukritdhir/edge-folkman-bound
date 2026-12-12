import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 2–3 of the rows of group 11 of the block certificate d = 12. -/

namespace F271

theorem tile_12_11_2 : tileOK (cfg 12) (g0 11) (g1 11) (g0 2) (g1 2) (bdList 12 11) (bdList 12 2) (cellsOf 11) (Ulist 12 11 2) (Dllist 12 11) = true := by decide +kernel
theorem tile_12_11_3 : tileOK (cfg 12) (g0 11) (g1 11) (g0 3) (g1 3) (bdList 12 11) (bdList 12 3) (cellsOf 11) (Ulist 12 11 3) (Dllist 12 11) = true := by decide +kernel

end F271
