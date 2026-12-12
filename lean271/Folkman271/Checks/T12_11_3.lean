import Folkman271.Data.Index

/-! Kernel evaluation of the tiles 6–7 of the rows of group 11 of the block certificate d = 12. -/

namespace F271

theorem tile_12_11_6 : tileOK (cfg 12) (g0 11) (g1 11) (g0 6) (g1 6) (bdList 12 11) (bdList 12 6) (cellsOf 11) (Ulist 12 11 6) (Dllist 12 11) = true := by decide +kernel
theorem tile_12_11_7 : tileOK (cfg 12) (g0 11) (g1 11) (g0 7) (g1 7) (bdList 12 11) (bdList 12 7) (cellsOf 11) (Ulist 12 11 7) (Dllist 12 11) = true := by decide +kernel

end F271
