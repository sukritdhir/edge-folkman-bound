import Folkman271.Checks.Tiles1
import Folkman271.Checks.Tiles2
import Folkman271.Checks.Tiles3
import Folkman271.Checks.Tiles4
import Folkman271.Checks.Tiles6
import Folkman271.Checks.Tiles12

/-! All tiles and row bounds of the six block certificates. -/

namespace F271

/-- The six block certificates. -/
def dList : List Nat := [1, 2, 3, 4, 6, 12]

theorem tiles_all {d : Nat} (hd : d ∈ dList) (a b : Nat) (ha : a < 12) (hb : b < 12) :
    tileOK (cfg d) (g0 a) (g1 a) (g0 b) (g1 b) (bdList d a) (bdList d b) (cellsOf a) (Ulist d a b)
      (Dllist d a) = true := by
  simp only [dList, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact tiles_1 a b ha hb
  · exact tiles_2 a b ha hb
  · exact tiles_3 a b ha hb
  · exact tiles_4 a b ha hb
  · exact tiles_6 a b ha hb
  · exact tiles_12 a b ha hb

theorem bounds_all {d : Nat} (hd : d ∈ dList) (a : Nat) (ha : a < 12) :
    boundOK (Ulist d a) (Dllist d a) = true := by
  simp only [dList, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bounds_1 a ha
  · exact bounds_2 a ha
  · exact bounds_3 a ha
  · exact bounds_4 a ha
  · exact bounds_6 a ha
  · exact bounds_12 a ha

end F271
