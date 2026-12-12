import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Folkman288.Fourier
import Folkman272.Checks.Basic

/-!
# The Fourier transform on `(Z/2)^6`

The group `(Z/2)^6` is coded by the numbers `0, …, 63` with `^^^`; its characters are the restrictions of
the characters `chi a` of `(Z/2)^8` (`Folkman288/Fourier.lean`) to `a < 64`.  The orthogonality
`∑ₐ chi a z = 64 [z = 0]` for `z < 64` is checked by the kernel (`orth64Check`).  From it:
`64 ∑_g x(g, i) x(g ^^^ k, j) = ∑ₐ chi a k · x̂(a, i) · x̂(a, j)`.
-/

open Finset

namespace F272

open F288 (chi chi_zero sum_range_eq_list)

theorem xor_lt64 {a b : Nat} (ha : a < 64) (hb : b < 64) : a ^^^ b < 64 :=
  Nat.xor_lt_two_pow (n := 6) ha hb

theorem chi_xor {a u v : Nat} (hu : u < 64) (hv : v < 64) :
    chi a (u ^^^ v) = chi a u * chi a v :=
  F288.chi_xor (by omega) (by omega)

/-- Re-indexing a sum over the group by a translation. -/
theorem sum_xor (f : Nat → Int) {k : Nat} (hk : k < 64) :
    ∑ g ∈ range 64, f (g ^^^ k) = ∑ g ∈ range 64, f g := by
  apply Finset.sum_nbij' (fun g => g ^^^ k) (fun g => g ^^^ k)
  · intro g hg; simp only [Finset.mem_range] at hg ⊢; exact xor_lt64 hg hk
  · intro g hg; simp only [Finset.mem_range] at hg ⊢; exact xor_lt64 hg hk
  · intro g _; simp
  · intro g _; simp
  · intro g _; rfl

theorem chi_orth {z : Nat} (hz : z < 64) :
    ∑ a ∈ range 64, chi a z = if z = 0 then 64 else 0 := by
  have := List.all_eq_true.1 orth64Check_eq z (List.mem_range.2 hz)
  simp only [beq_iff_eq] at this
  rw [sum_range_eq_list, this]

/-- The Fourier transform in the group variable. -/
def xhat (x : Nat → Nat → Int) (a i : Nat) : Int := ∑ g ∈ range 64, chi a g * x g i

/-- Parseval's identity with a translation. -/
theorem parseval (x : Nat → Nat → Int) (i j : Nat) {k : Nat} (hk : k < 64) :
    ∑ a ∈ range 64, chi a k * xhat x a i * xhat x a j =
      64 * ∑ g ∈ range 64, x g i * x (g ^^^ k) j := by
  calc ∑ a ∈ range 64, chi a k * xhat x a i * xhat x a j
      = ∑ a ∈ range 64, ∑ h ∈ range 64, ∑ h' ∈ range 64,
          chi a (k ^^^ h ^^^ h') * (x h i * x h' j) := by
        apply Finset.sum_congr rfl; intro a _
        unfold xhat
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h hh
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h' hh'
        have hh := Finset.mem_range.1 hh
        have hh' := Finset.mem_range.1 hh'
        rw [chi_xor (xor_lt64 hk hh) hh', chi_xor hk hh]
        ring
    _ = ∑ h ∈ range 64, ∑ h' ∈ range 64,
          (x h i * x h' j) * ∑ a ∈ range 64, chi a (k ^^^ h ^^^ h') := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h' _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        ring
    _ = ∑ h ∈ range 64, ∑ h' ∈ range 64,
          (x h i * x h' j) * (if h' = h ^^^ k then 64 else 0) := by
        apply Finset.sum_congr rfl; intro h hh
        apply Finset.sum_congr rfl; intro h' hh'
        have hh := Finset.mem_range.1 hh
        have hh' := Finset.mem_range.1 hh'
        rw [chi_orth (xor_lt64 (xor_lt64 hk hh) hh')]
        congr 1
        have : (k ^^^ h ^^^ h' = 0) ↔ (h' = h ^^^ k) := by
          constructor
          · intro e
            have e2 : (k ^^^ h ^^^ h') ^^^ h' = 0 ^^^ h' := by rw [e]
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at e2
            rw [← e2, Nat.xor_comm]
          · intro e; rw [e, Nat.xor_comm h k, Nat.xor_self]
        simp only [this]
    _ = 64 * ∑ g ∈ range 64, x g i * x (g ^^^ k) j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h hh
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq' (range 64) (h ^^^ k)]
        rw [ite_eq_left (Finset.mem_range.2 (xor_lt64 (Finset.mem_range.1 hh) hk))]
        ring

end F272
