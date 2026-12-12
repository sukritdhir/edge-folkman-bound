import Folkman271.Data.Index

/-! Two small kernel checks: the lengths of the data lists, and a bound on the packed block entries
(no digit of `bPk` overflows). -/

noncomputable section

namespace F271

/-- Every data list has at most 683 items. -/
def lenCheck : Bool :=
  [1, 2, 3, 4, 6, 12].all fun d => (List.range 12).all fun a => Nat.ble (bdList d a).length 683

theorem lenCheck_eq : lenCheck = true := by decide +kernel

/-- The packed block entries of a row (with `s² = 2^18`) fit in a digit. -/
def cellBoundCheck : Bool :=
  (List.range 683).all fun i =>
    Nat.blt (lsum (fun code => 3 * (code / 16384) * 262144) (nthL (cellsOf (i / 57)) (i % 57)) +
      2 * dOf i * 262144) X

theorem cellBoundCheck_eq : cellBoundCheck = true := by decide +kernel

end F271
