import Folkman272.Defs

/-! Kernel evaluation of the cell table, in 15 parts of 9 rows. -/

namespace F272

theorem cellsPart_0 : cellsPart (9 * 0) 9 = true := by decide +kernel
theorem cellsPart_1 : cellsPart (9 * 1) 9 = true := by decide +kernel
theorem cellsPart_2 : cellsPart (9 * 2) 9 = true := by decide +kernel
theorem cellsPart_3 : cellsPart (9 * 3) 9 = true := by decide +kernel
theorem cellsPart_4 : cellsPart (9 * 4) 9 = true := by decide +kernel
theorem cellsPart_5 : cellsPart (9 * 5) 9 = true := by decide +kernel
theorem cellsPart_6 : cellsPart (9 * 6) 9 = true := by decide +kernel
theorem cellsPart_7 : cellsPart (9 * 7) 9 = true := by decide +kernel
theorem cellsPart_8 : cellsPart (9 * 8) 9 = true := by decide +kernel
theorem cellsPart_9 : cellsPart (9 * 9) 9 = true := by decide +kernel
theorem cellsPart_10 : cellsPart (9 * 10) 9 = true := by decide +kernel
theorem cellsPart_11 : cellsPart (9 * 11) 9 = true := by decide +kernel
theorem cellsPart_12 : cellsPart (9 * 12) 9 = true := by decide +kernel
theorem cellsPart_13 : cellsPart (9 * 13) 9 = true := by decide +kernel
theorem cellsPart_14 : cellsPart (9 * 14) 9 = true := by decide +kernel

/-- All parts of the cell test. -/
theorem cellsParts (k : Nat) (hk : k < 15) : cellsPart (9 * k) 9 = true := by
  match k, hk with
  | 0, _ => exact cellsPart_0
  | 1, _ => exact cellsPart_1
  | 2, _ => exact cellsPart_2
  | 3, _ => exact cellsPart_3
  | 4, _ => exact cellsPart_4
  | 5, _ => exact cellsPart_5
  | 6, _ => exact cellsPart_6
  | 7, _ => exact cellsPart_7
  | 8, _ => exact cellsPart_8
  | 9, _ => exact cellsPart_9
  | 10, _ => exact cellsPart_10
  | 11, _ => exact cellsPart_11
  | 12, _ => exact cellsPart_12
  | 13, _ => exact cellsPart_13
  | 14, _ => exact cellsPart_14
  | n + 15, h => exact absurd h (by omega)

theorem cellsRow_eq (i : Nat) (hi : i < 129) :
    ((List.range 129).all fun j =>
      cell i j == (((contribs.filter fun c => c.1 == i).filter fun c => c.2.1 == j).map
        fun c => (c.2.2.1, c.2.2.2))) = true :=
  List.all_eq_true.1 (cellsParts (i / 9) (by omega)) i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end F272
