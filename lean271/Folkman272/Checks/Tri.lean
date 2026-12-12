import Folkman272.Defs

/-! Kernel evaluation of the lifted triangles, in 32 parts. -/

namespace F272

theorem triPart_0 : triPart (2 * 0) 2 = true := by decide +kernel
theorem triPart_1 : triPart (2 * 1) 2 = true := by decide +kernel
theorem triPart_2 : triPart (2 * 2) 2 = true := by decide +kernel
theorem triPart_3 : triPart (2 * 3) 2 = true := by decide +kernel
theorem triPart_4 : triPart (2 * 4) 2 = true := by decide +kernel
theorem triPart_5 : triPart (2 * 5) 2 = true := by decide +kernel
theorem triPart_6 : triPart (2 * 6) 2 = true := by decide +kernel
theorem triPart_7 : triPart (2 * 7) 2 = true := by decide +kernel
theorem triPart_8 : triPart (2 * 8) 2 = true := by decide +kernel
theorem triPart_9 : triPart (2 * 9) 2 = true := by decide +kernel
theorem triPart_10 : triPart (2 * 10) 2 = true := by decide +kernel
theorem triPart_11 : triPart (2 * 11) 2 = true := by decide +kernel
theorem triPart_12 : triPart (2 * 12) 2 = true := by decide +kernel
theorem triPart_13 : triPart (2 * 13) 2 = true := by decide +kernel
theorem triPart_14 : triPart (2 * 14) 2 = true := by decide +kernel
theorem triPart_15 : triPart (2 * 15) 2 = true := by decide +kernel
theorem triPart_16 : triPart (2 * 16) 2 = true := by decide +kernel
theorem triPart_17 : triPart (2 * 17) 2 = true := by decide +kernel
theorem triPart_18 : triPart (2 * 18) 2 = true := by decide +kernel
theorem triPart_19 : triPart (2 * 19) 2 = true := by decide +kernel
theorem triPart_20 : triPart (2 * 20) 2 = true := by decide +kernel
theorem triPart_21 : triPart (2 * 21) 2 = true := by decide +kernel
theorem triPart_22 : triPart (2 * 22) 2 = true := by decide +kernel
theorem triPart_23 : triPart (2 * 23) 2 = true := by decide +kernel
theorem triPart_24 : triPart (2 * 24) 2 = true := by decide +kernel
theorem triPart_25 : triPart (2 * 25) 2 = true := by decide +kernel
theorem triPart_26 : triPart (2 * 26) 2 = true := by decide +kernel
theorem triPart_27 : triPart (2 * 27) 2 = true := by decide +kernel
theorem triPart_28 : triPart (2 * 28) 2 = true := by decide +kernel
theorem triPart_29 : triPart (2 * 29) 2 = true := by decide +kernel
theorem triPart_30 : triPart (2 * 30) 2 = true := by decide +kernel
theorem triPart_31 : triPart (2 * 31) 2 = true := by decide +kernel

/-- All parts of the lifted-triangle test. -/
theorem triParts (k : Nat) (hk : k < 32) : triPart (2 * k) 2 = true := by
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

theorem triAtG_eq (g : Nat) (hg : g < 64) : triAtG g = true :=
  List.all_eq_true.1 (triParts (g / 2) (by omega)) g (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end F272
