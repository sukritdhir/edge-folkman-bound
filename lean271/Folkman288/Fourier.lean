import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Folkman288.Checks.Par
import Folkman288.Checks.Orth

/-!
# The Fourier transform on `(Z/2)^8`

The group `(Z/2)^8` is coded by the numbers `0, …, 255`, with `^^^` as the group operation, and
`chi a k = ±1` is its character table.  The two facts used are the multiplicativity
`chi a (u ^^^ v) = chi a u * chi a v` and the orthogonality `∑ₐ chi a z = 256 [z = 0]`.  From them:
`256 ∑_g x(g, i) x(g ^^^ k, j) = ∑ₐ chi a k · x̂(a, i) · x̂(a, j)`.
-/

open Finset

namespace F288

theorem xor_lt256 {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 :=
  Nat.xor_lt_two_pow (n := 8) ha hb

theorem land_lt256 (a : Nat) {b : Nat} (hb : b < 256) : a &&& b < 256 :=
  Nat.and_lt_two_pow (n := 8) a hb

/-- Re-indexing a sum over the group by a translation. -/
theorem sum_xor (f : Nat → Int) {k : Nat} (hk : k < 256) :
    ∑ g ∈ range 256, f (g ^^^ k) = ∑ g ∈ range 256, f g := by
  apply Finset.sum_nbij' (fun g => g ^^^ k) (fun g => g ^^^ k)
  · intro g hg; simp only [Finset.mem_range] at hg ⊢; exact xor_lt256 hg hk
  · intro g hg; simp only [Finset.mem_range] at hg ⊢; exact xor_lt256 hg hk
  · intro g _; simp
  · intro g _; simp
  · intro g _; rfl

theorem xor16 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    ((a0 ^^ b0) ^^ (a1 ^^ b1) ^^ (a2 ^^ b2) ^^ (a3 ^^ b3) ^^ (a4 ^^ b4) ^^ (a5 ^^ b5) ^^
      (a6 ^^ b6) ^^ (a7 ^^ b7)) =
    ((a0 ^^ a1 ^^ a2 ^^ a3 ^^ a4 ^^ a5 ^^ a6 ^^ a7) ^^ (b0 ^^ b1 ^^ b2 ^^ b3 ^^ b4 ^^ b5 ^^ b6 ^^ b7)) := by
  decide +kernel

theorem par8_xor (x y : Nat) : par8 (x ^^^ y) = (par8 x ^^ par8 y) := by
  unfold par8
  simp only [Nat.testBit_xor]
  exact xor16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem parTab_testBit {n : Nat} (hn : n < 256) : parTab.testBit n = par8 n := by
  have := List.all_eq_true.1 parCheck_eq n (List.mem_range.2 hn)
  simpa using this

theorem land_xor (a u v : Nat) : a &&& (u ^^^ v) = (a &&& u) ^^^ (a &&& v) := by
  rw [Nat.land_comm, Nat.and_xor_distrib_right, Nat.land_comm u, Nat.land_comm v]

theorem chi_xor {a u v : Nat} (hu : u < 256) (hv : v < 256) :
    chi a (u ^^^ v) = chi a u * chi a v := by
  unfold chi
  rw [land_xor, parTab_testBit (xor_lt256 (land_lt256 a hu) (land_lt256 a hv)), par8_xor,
    parTab_testBit (land_lt256 a hu), parTab_testBit (land_lt256 a hv)]
  cases par8 (a &&& u) <;> cases par8 (a &&& v) <;> simp

theorem parTab_zero : parTab.testBit 0 = false := by decide +kernel

theorem chi_zero (a : Nat) : chi a 0 = 1 := by
  unfold chi; simp only [Nat.and_zero, parTab_zero]; rfl

theorem chi_sq {a k : Nat} : chi a k * chi a k = 1 := by
  unfold chi; split_ifs <;> simp

theorem sum_range_eq_list (n : Nat) (f : Nat → Int) :
    ∑ a ∈ range n, f a = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem chi_orth {z : Nat} (hz : z < 256) :
    ∑ a ∈ range 256, chi a z = if z = 0 then 256 else 0 := by
  have := List.all_eq_true.1 orthCheck_eq z (List.mem_range.2 hz)
  simp only [beq_iff_eq] at this
  rw [sum_range_eq_list, this]

/-- The Fourier transform in the group variable. -/
def xhat (x : Nat → Nat → Int) (a i : Nat) : Int := ∑ g ∈ range 256, chi a g * x g i

/-- Parseval's identity with a translation. -/
theorem parseval (x : Nat → Nat → Int) (i j : Nat) {k : Nat} (hk : k < 256) :
    ∑ a ∈ range 256, chi a k * xhat x a i * xhat x a j =
      256 * ∑ g ∈ range 256, x g i * x (g ^^^ k) j := by
  calc ∑ a ∈ range 256, chi a k * xhat x a i * xhat x a j
      = ∑ a ∈ range 256, ∑ h ∈ range 256, ∑ h' ∈ range 256,
          chi a (k ^^^ h ^^^ h') * (x h i * x h' j) := by
        apply Finset.sum_congr rfl; intro a _
        unfold xhat
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h hh
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h' hh'
        have hh := Finset.mem_range.1 hh
        have hh' := Finset.mem_range.1 hh'
        rw [chi_xor (xor_lt256 hk hh) hh', chi_xor hk hh]
        ring
    _ = ∑ h ∈ range 256, ∑ h' ∈ range 256,
          (x h i * x h' j) * ∑ a ∈ range 256, chi a (k ^^^ h ^^^ h') := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h' _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        ring
    _ = ∑ h ∈ range 256, ∑ h' ∈ range 256,
          (x h i * x h' j) * (if h' = h ^^^ k then 256 else 0) := by
        apply Finset.sum_congr rfl; intro h hh
        apply Finset.sum_congr rfl; intro h' hh'
        have hh := Finset.mem_range.1 hh
        have hh' := Finset.mem_range.1 hh'
        rw [chi_orth (xor_lt256 (xor_lt256 hk hh) hh')]
        congr 1
        have : (k ^^^ h ^^^ h' = 0) ↔ (h' = h ^^^ k) := by
          constructor
          · intro e
            have e2 : (k ^^^ h ^^^ h') ^^^ h' = 0 ^^^ h' := by rw [e]
            rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at e2
            rw [← e2, Nat.xor_comm]
          · intro e; rw [e, Nat.xor_comm h k, Nat.xor_self]
        simp only [this]
    _ = 256 * ∑ g ∈ range 256, x g i * x (g ^^^ k) j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h hh
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq' (range 256) (h ^^^ k)]
        rw [ite_eq_left (Finset.mem_range.2 (xor_lt256 (Finset.mem_range.1 hh) hk))]
        ring

end F288
