import Folkman288.Defs

/-! Kernel evaluation of `triCheck` and of the lifted triangles, in 32 parts. -/

namespace F288

theorem triCheck_eq : triCheck = true := by decide +kernel

theorem triPart_0 : triPart (8 * 0) 8 = true := by decide +kernel
theorem triPart_1 : triPart (8 * 1) 8 = true := by decide +kernel
theorem triPart_2 : triPart (8 * 2) 8 = true := by decide +kernel
theorem triPart_3 : triPart (8 * 3) 8 = true := by decide +kernel
theorem triPart_4 : triPart (8 * 4) 8 = true := by decide +kernel
theorem triPart_5 : triPart (8 * 5) 8 = true := by decide +kernel
theorem triPart_6 : triPart (8 * 6) 8 = true := by decide +kernel
theorem triPart_7 : triPart (8 * 7) 8 = true := by decide +kernel
theorem triPart_8 : triPart (8 * 8) 8 = true := by decide +kernel
theorem triPart_9 : triPart (8 * 9) 8 = true := by decide +kernel
theorem triPart_10 : triPart (8 * 10) 8 = true := by decide +kernel
theorem triPart_11 : triPart (8 * 11) 8 = true := by decide +kernel
theorem triPart_12 : triPart (8 * 12) 8 = true := by decide +kernel
theorem triPart_13 : triPart (8 * 13) 8 = true := by decide +kernel
theorem triPart_14 : triPart (8 * 14) 8 = true := by decide +kernel
theorem triPart_15 : triPart (8 * 15) 8 = true := by decide +kernel
theorem triPart_16 : triPart (8 * 16) 8 = true := by decide +kernel
theorem triPart_17 : triPart (8 * 17) 8 = true := by decide +kernel
theorem triPart_18 : triPart (8 * 18) 8 = true := by decide +kernel
theorem triPart_19 : triPart (8 * 19) 8 = true := by decide +kernel
theorem triPart_20 : triPart (8 * 20) 8 = true := by decide +kernel
theorem triPart_21 : triPart (8 * 21) 8 = true := by decide +kernel
theorem triPart_22 : triPart (8 * 22) 8 = true := by decide +kernel
theorem triPart_23 : triPart (8 * 23) 8 = true := by decide +kernel
theorem triPart_24 : triPart (8 * 24) 8 = true := by decide +kernel
theorem triPart_25 : triPart (8 * 25) 8 = true := by decide +kernel
theorem triPart_26 : triPart (8 * 26) 8 = true := by decide +kernel
theorem triPart_27 : triPart (8 * 27) 8 = true := by decide +kernel
theorem triPart_28 : triPart (8 * 28) 8 = true := by decide +kernel
theorem triPart_29 : triPart (8 * 29) 8 = true := by decide +kernel
theorem triPart_30 : triPart (8 * 30) 8 = true := by decide +kernel
theorem triPart_31 : triPart (8 * 31) 8 = true := by decide +kernel

/-- All parts of the lifted-triangle test. -/
theorem triParts (k : Nat) (hk : k < 32) : triPart (8 * k) 8 = true := by
  match k, hk with
  | 0, _ => exact triPart_0
  | 1, _ => exact triPart_1
  | 2, _ => exact triPart_2
  | 3, _ => exact triPart_3
  | 4, _ => exact triPart_4
  | 5, _ => exact triPart_5
  | 6, _ => exact triPart_6
  | 7, _ => exact triPart_7
  | 8, _ => exact triPart_8
  | 9, _ => exact triPart_9
  | 10, _ => exact triPart_10
  | 11, _ => exact triPart_11
  | 12, _ => exact triPart_12
  | 13, _ => exact triPart_13
  | 14, _ => exact triPart_14
  | 15, _ => exact triPart_15
  | 16, _ => exact triPart_16
  | 17, _ => exact triPart_17
  | 18, _ => exact triPart_18
  | 19, _ => exact triPart_19
  | 20, _ => exact triPart_20
  | 21, _ => exact triPart_21
  | 22, _ => exact triPart_22
  | 23, _ => exact triPart_23
  | 24, _ => exact triPart_24
  | 25, _ => exact triPart_25
  | 26, _ => exact triPart_26
  | 27, _ => exact triPart_27
  | 28, _ => exact triPart_28
  | 29, _ => exact triPart_29
  | 30, _ => exact triPart_30
  | 31, _ => exact triPart_31
  | n + 32, h => exact absurd h (by omega)

theorem triAtG_eq (g : Nat) (hg : g < 256) : triAtG g = true :=
  List.all_eq_true.1 (triParts (g / 8) (by omega)) g (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end F288
