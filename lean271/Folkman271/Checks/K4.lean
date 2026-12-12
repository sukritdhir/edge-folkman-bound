import Folkman271.Checks.K4a
import Folkman271.Checks.K4b

/-! The K4 test holds at every vertex. -/

namespace F271

/-- All parts of the K4 test. -/
theorem k4Parts (k : Nat) (hk : k < 34) : k4Part (8 * k) 8 = true := by
  match k, hk with
  | 0, _ => exact k4Part_0
  | 1, _ => exact k4Part_1
  | 2, _ => exact k4Part_2
  | 3, _ => exact k4Part_3
  | 4, _ => exact k4Part_4
  | 5, _ => exact k4Part_5
  | 6, _ => exact k4Part_6
  | 7, _ => exact k4Part_7
  | 8, _ => exact k4Part_8
  | 9, _ => exact k4Part_9
  | 10, _ => exact k4Part_10
  | 11, _ => exact k4Part_11
  | 12, _ => exact k4Part_12
  | 13, _ => exact k4Part_13
  | 14, _ => exact k4Part_14
  | 15, _ => exact k4Part_15
  | 16, _ => exact k4Part_16
  | 17, _ => exact k4Part_17
  | 18, _ => exact k4Part_18
  | 19, _ => exact k4Part_19
  | 20, _ => exact k4Part_20
  | 21, _ => exact k4Part_21
  | 22, _ => exact k4Part_22
  | 23, _ => exact k4Part_23
  | 24, _ => exact k4Part_24
  | 25, _ => exact k4Part_25
  | 26, _ => exact k4Part_26
  | 27, _ => exact k4Part_27
  | 28, _ => exact k4Part_28
  | 29, _ => exact k4Part_29
  | 30, _ => exact k4Part_30
  | 31, _ => exact k4Part_31
  | 32, _ => exact k4Part_32
  | 33, _ => exact k4Part_33
  | n + 34, h => exact absurd h (by omega)

theorem k4At_eq (u : Nat) (hu : u < 271) : k4At u = true :=
  List.all_eq_true.1 (k4Parts (u / 8) (by omega)) u (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end F271
