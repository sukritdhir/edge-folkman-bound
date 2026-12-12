import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Folkman271.Tile

/-!
# What the recursion helpers and the packed arithmetic compute

`natSum`, `natAll`, `zipSum`, `lsum`, `nthN`, `nthL`, `nthLL` are finite sums, conjunctions and list
lookups.  A number written in base `X = 2^64` with digits below `X` has these digits (`pk_digit`), its
blocks of `q` digits (`pk_blk`), and two such numbers add digit by digit (`pk_add`).  The product of a
multiplier block and a column block is the correlation of their digits (`mul_colB`).
-/

open Finset

namespace F271

/-! ## Recursion helpers -/

theorem natSum_eq (f : Nat → Nat) (n : Nat) : natSum f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem natAll_eq (p : Nat → Bool) (n : Nat) : natAll p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    show (natAll p n && p n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact h1 k h
      · subst h; exact h2
    · intro h; exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

theorem zipSum_eq (f : Nat → Nat → Nat) (la lb : List Nat) :
    zipSum f la lb = ∑ t ∈ range (min la.length lb.length), f (la.getD t 0) (lb.getD t 0) := by
  induction la generalizing lb with
  | nil => simp; rfl
  | cons xa la ih =>
    cases lb with
    | nil => simp; rfl
    | cons xb lb =>
      show f xa xb + zipSum f la lb = _
      rw [ih, List.length_cons, List.length_cons, Nat.add_min_add_right, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

theorem lsum_eq (f : Nat → Nat) (l : List Nat) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => show f x + lsum f l = _; rw [ih]; simp

theorem nthN_eq (l : List Nat) (m : Nat) : nthN l m = l.getD m 0 := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih => cases m with
    | zero => rfl
    | succ m => show nthN l m = _; rw [ih]; simp

theorem nthL_eq (l : List (List Nat)) (m : Nat) : nthL l m = l.getD m [] := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih => cases m with
    | zero => rfl
    | succ m => show nthL l m = _; rw [ih]; simp

theorem nthLL_eq (l : List (List (List Nat))) (m : Nat) : nthLL l m = l.getD m [] := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih => cases m with
    | zero => rfl
    | succ m => show nthLL l m = _; rw [ih]; simp

/-! ## Digits in base `X = 2^64` -/

theorem X_eq : X = 2 ^ 64 := by decide

theorem X_pos : 0 < X := by decide

theorem shr_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b

theorem shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

theorem two_pow_64 (k : Nat) : (2 : Nat) ^ (64 * k) = X ^ k := by rw [X_eq, ← pow_mul]

theorem dg_eq (u p : Nat) : dg u p = u / X ^ p % X := by
  unfold dg
  rw [Nat.mul_eq, shr_eq, two_pow_64]
  rfl

theorem dg_lt (u p : Nat) : dg u p < X := by rw [dg_eq]; exact Nat.mod_lt _ X_pos

/-- The number with the digits `v 0, …, v (M - 1)` in base `X`. -/
def pk (v : Nat → Nat) (M : Nat) : Nat := ∑ u ∈ range M, v u * X ^ u

theorem pk_lt (v : Nat → Nat) (M : Nat) (hv : ∀ u < M, v u < X) : pk v M < X ^ M := by
  induction M with
  | zero => simp [pk]
  | succ M ih =>
    have h1 : pk v M < X ^ M := ih (fun u hu => hv u (by omega))
    have h2 : v M + 1 ≤ X := hv M (by omega)
    have e : pk v (M + 1) = pk v M + v M * X ^ M := by unfold pk; rw [Finset.sum_range_succ]
    rw [e, pow_succ]
    calc pk v M + v M * X ^ M < X ^ M + v M * X ^ M := by omega
      _ = (v M + 1) * X ^ M := by ring
      _ ≤ X * X ^ M := Nat.mul_le_mul_right _ h2
      _ = X ^ M * X := by ring

theorem pk_add_len (v : Nat → Nat) (a b : Nat) :
    pk v (a + b) = pk v a + X ^ a * pk (fun u => v (a + u)) b := by
  unfold pk
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro u _; rw [pow_add]; ring

theorem pk_add (v w : Nat → Nat) (M : Nat) : pk v M + pk w M = pk (fun u => v u + w u) M := by
  unfold pk; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u _; ring

/-- The digit `u0` of a packed number. -/
theorem pk_digit (v : Nat → Nat) (M : Nat) (hv : ∀ u < M, v u < X) {u0 : Nat} (h : u0 < M) :
    dg (pk v M) u0 = v u0 := by
  have hM : M = u0 + (1 + (M - u0 - 1)) := by omega
  have e1 : pk v M = pk v u0 + X ^ u0 * (v u0 + X * pk (fun u => v (u0 + (1 + u))) (M - u0 - 1)) := by
    rw [hM, pk_add_len, pk_add_len (fun u => v (u0 + u)) 1]
    simp [pk]
  have h1 : pk v u0 < X ^ u0 := pk_lt v u0 (fun u hu => hv u (by omega))
  rw [dg_eq, e1, Nat.add_mul_div_left _ _ (pow_pos X_pos u0), Nat.div_eq_of_lt h1, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hv u0 h)]

/-- The digits of `u mod X^q`. -/
theorem mod_digits (u q : Nat) : u % X ^ q = pk (fun p => dg u p) q := by
  induction q with
  | zero => simp [pk, Nat.mod_one]
  | succ q ih => rw [Nat.mod_pow_succ, ih]; unfold pk; rw [Finset.sum_range_succ]; simp only [dg_eq]; ring

theorem dg_div (u a p : Nat) : dg (u / X ^ a) p = dg u (a + p) := by
  rw [dg_eq, dg_eq, Nat.div_div_eq_div_mul, ← pow_add]

/-- A block of `q` digits. -/
theorem blk_eq (c : Cfg) (u s : Nat) : blk c u s = pk (fun p => dg u (c.q * s + p)) c.q := by
  have e : blk c u s = (u / X ^ (c.q * s)) % X ^ c.q := by
    unfold blk
    rw [Nat.mul_eq, Nat.mul_eq, shr_eq, Nat.pow_eq, mul_assoc, two_pow_64, two_pow_64]
    rfl
  rw [e, mod_digits]
  unfold pk
  apply Finset.sum_congr rfl; intro p _
  simp only [dg_div]

theorem dg_blk (c : Cfg) (u s : Nat) {p : Nat} (hp : p < c.q) : dg (blk c u s) p = dg u (c.q * s + p) := by
  rw [blk_eq]; exact pk_digit _ _ (fun p _ => dg_lt _ _) hp

theorem dg_blk_add (c : Cfg) (u v s s' : Nat) (h : ∀ p < c.q, dg u (c.q * s + p) + dg v (c.q * s' + p) < X)
    {p : Nat} (hp : p < c.q) :
    dg (blk c u s + blk c v s') p = dg u (c.q * s + p) + dg v (c.q * s' + p) := by
  rw [blk_eq, blk_eq, pk_add]; exact pk_digit _ _ h hp

/-- Re-indexing a double sum over blocks and digits. -/
theorem pk_double (f : Nat → Nat → Nat) (q M : Nat) (hq : 0 < q) :
    ∑ s ∈ range M, ∑ p ∈ range q, f s p * X ^ (q * s + p) = pk (fun u => f (u / q) (u % q)) (q * M) := by
  induction M with
  | zero => simp [pk]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, pk_add_len]
    congr 1
    unfold pk
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p hp
    have hp := Finset.mem_range.1 hp
    have e1 : (q * M + p) / q = M := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hp, zero_add]
    have e2 : (q * M + p) % q = p := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
    simp only [e1, e2, pow_add]
    ring

/-- The digit `q s + p` of a double sum. -/
theorem dg_double (f : Nat → Nat → Nat) (q M : Nat) (hq : 0 < q) (hf : ∀ s < M, ∀ p < q, f s p < X)
    {s p : Nat} (hs : s < M) (hp : p < q) :
    dg (∑ s ∈ range M, ∑ p ∈ range q, f s p * X ^ (q * s + p)) (q * s + p) = f s p := by
  have e1 : (q * s + p) / q = s := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hp, zero_add]
  have e2 : (q * s + p) % q = p := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  rw [pk_double f q M hq, pk_digit]
  · simp only [e1, e2]
  · intro u hu
    apply hf
    · exact (Nat.div_lt_iff_lt_mul hq).2 (by rw [mul_comm]; exact hu)
    · exact Nat.mod_lt _ hq
  · have : q * (s + 1) ≤ q * M := Nat.mul_le_mul_left _ hs
    rw [Nat.mul_add] at this; omega

/-! ## Products of blocks -/

/-- The correlation of two digit sequences: `∑_{r + (n - 1) = p + r'} a r * b r'`. -/
def corr (n : Nat) (a b : Nat → Nat) (p : Nat) : Nat :=
  ∑ r ∈ range n, ∑ r' ∈ range n, if r + (n - 1) = p + r' then a r * b r' else 0

theorem corr_le (n : Nat) (a b : Nat → Nat) (B : Nat) (ha : ∀ r, a r ≤ B) (hb : ∀ r, b r ≤ B) (p : Nat) :
    corr n a b p ≤ n * n * (B * B) := by
  unfold corr
  have h : ∀ r ∈ range n, (∑ r' ∈ range n, if r + (n - 1) = p + r' then a r * b r' else 0) ≤ n * (B * B) := by
    intro r _
    have h2 : ∀ r' ∈ range n, (if r + (n - 1) = p + r' then a r * b r' else 0) ≤ B * B := by
      intro r' _
      split_ifs
      · exact Nat.mul_le_mul (ha r) (hb r')
      · exact Nat.zero_le _
    calc (∑ r' ∈ range n, if r + (n - 1) = p + r' then a r * b r' else 0) ≤ ∑ _r' ∈ range n, B * B :=
          Finset.sum_le_sum h2
      _ = n * (B * B) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
  calc _ ≤ ∑ _r ∈ range n, n * (B * B) := Finset.sum_le_sum h
    _ = n * n * (B * B) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_assoc]

/-- The product of a multiplier block and a column block is the correlation of the digits. -/
theorem mul_colB (n : Nat) (a b : Nat → Nat) :
    (∑ r ∈ range n, a r * X ^ r) * (∑ r' ∈ range n, b r' * X ^ (n - 1 - r')) =
      ∑ p ∈ range (2 * n - 1), corr n a b p * X ^ p := by
  rw [Finset.sum_mul_sum]
  unfold corr
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r' hr' => ?_)
  have hr := Finset.mem_range.1 hr
  have hr' := Finset.mem_range.1 hr'
  rw [Finset.sum_eq_single (r + (n - 1) - r')]
  · rw [ite_eq_left (by omega)]
    have e : r + (n - 1 - r') = r + (n - 1) - r' := by omega
    rw [mul_mul_mul_comm, ← pow_add, e]
  · intro p _ hp; rw [ite_eq_right (by omega)]; simp
  · intro h; exfalso; exact h (Finset.mem_range.2 (by omega))

theorem sum_reflect (f : Nat → Nat) (n : Nat) : ∑ r ∈ range n, f (n - 1 - r) = ∑ r ∈ range n, f r := by
  apply Finset.sum_nbij' (fun r => n - 1 - r) (fun r => n - 1 - r)
  · intro a ha; simp only [Finset.mem_range] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_range] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_range] at ha; omega
  · intro a ha; simp only [Finset.mem_range] at ha; omega
  · intro a _; rfl

end F271
