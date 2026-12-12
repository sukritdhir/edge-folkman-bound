import Folkman271.Cyclo
import Folkman271.Checks.Basic
import Folkman271.Checks.Cells

/-!
# The twelve blocks of the matrix of Lemma 3

For the frequency `k < 12` the block `Bk k` (683 × 683, complex) has the entries
`2 dᵢ [i = j] + 3 ∑ᵣ wᵣ ∑_{pairs (a, b) of edges of t_r with iₐ = i, i_b = j} (ω k)^(k_b - kₐ)`.
It is Hermitian, its entries are `∑ₘ Bcg m i j (ω k)^m` (via the cells of the kernel checks), and it is
positive semidefinite: `s² Bk = Lk Lk* + Rk` with `Rk = ∑ₘ Rg m (ω k)^m` diagonally dominant.
-/

open Finset ComplexConjugate

noncomputable section

namespace F271

open F288 (Tri)

/-! ## Facts from the kernel checks -/

theorem tri_bounds {r : Nat} (hr : r < 3031) :
    (triAt r).k1 < 12 ∧ (triAt r).k2 < 12 ∧ (triAt r).k3 < 12 ∧
      (triAt r).i1 < 683 ∧ (triAt r).i2 < 683 ∧ (triAt r).i3 < 683 := by
  have h := List.all_eq_true.1 triCheck_eq r (List.mem_range.2 hr)
  simp only [triBounds, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem wOf_lt (r : Nat) : wOf r < 2 ^ 21 := by
  unfold wOf F288.fld; exact Nat.mod_lt _ (by norm_num)

/-! ## List helpers -/

theorem list_sum_filter' {α M : Type*} [AddCommMonoid M] (l : List α) (p : α → Bool) (f : α → M) :
    ((l.filter p).map f).sum = (l.map fun c => if p c then f c else 0).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    by_cases hc : p c
    · simp [hc, ih]
    · simp [hc, ih]

theorem list_sum_flatMap' {α β M : Type*} [AddCommMonoid M] (l : List α) (F : α → List β) (g : β → M) :
    ((l.flatMap F).map g).sum = (l.map fun t => ((F t).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp [List.flatMap_cons, ih]

theorem list_sum_congr' {α M : Type*} [AddCommMonoid M] (l : List α) (f g : α → M) (h : ∀ t ∈ l, f t = g t) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

/-! ## The blocks -/

/-- The six ordered pairs of edges of a triangle orbit, as `(k_a, i_a, k_b, i_b)`. -/
def pairs6 (t : Tri) : List (Nat × Nat × Nat × Nat) :=
  [(t.k1, t.i1, t.k2, t.i2), (t.k2, t.i2, t.k1, t.i1), (t.k1, t.i1, t.k3, t.i3), (t.k3, t.i3, t.k1, t.i1),
   (t.k2, t.i2, t.k3, t.i3), (t.k3, t.i3, t.k2, t.i2)]

/-- The exponent `k_b - k_a mod 12` of a pair. -/
def pexp (pr : Nat × Nat × Nat × Nat) : Nat := (pr.2.2.1 + 12 - pr.1) % 12

/-- The value of a pair at the entry `(i, j)` (root `w`). -/
def pval (w : ℂ) (i j : Nat) (pr : Nat × Nat × Nat × Nat) : ℂ :=
  if pr.2.1 = i ∧ pr.2.2.2 = j then w ^ pexp pr else 0

/-- The contribution of a triangle orbit to the entry `(i, j)`. -/
def triB (w : ℂ) (i j : Nat) (t : Tri) : ℂ := ((pairs6 t).map (pval w i j)).sum

/-- The block of the frequency `k`. -/
def Bk (k i j : Nat) : ℂ :=
  (if i = j then 2 * (dOf i : ℂ) else 0) + 3 * ∑ r ∈ range 3031, (wOf r : ℂ) * triB (om k) i j (triAt r)

theorem triB_conj (k : Nat) (i j : Nat) (t : Tri) (h1 : t.k1 < 12) (h2 : t.k2 < 12) (h3 : t.k3 < 12) :
    triB (om k) j i t = conj (triB (om k) i j t) := by
  have hp : ∀ ka kb : Nat, ka < 12 → kb < 12 →
      conj (om k ^ ((ka + 12 - kb) % 12)) = om k ^ ((kb + 12 - ka) % 12) := by
    intro ka kb ha hb
    rw [conj_om_pow, om_pow_mod k (11 * _)]
    congr 1; omega
  unfold triB pairs6
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_add]
  unfold pval pexp
  simp only [apply_ite conj, map_zero]
  rw [hp _ _ h2 h1, hp _ _ h1 h2, hp _ _ h3 h1, hp _ _ h1 h3, hp _ _ h3 h2, hp _ _ h2 h3]
  simp only [and_comm]
  ring

/-- The blocks are Hermitian. -/
theorem Bk_conj (k i j : Nat) : Bk k j i = conj (Bk k i j) := by
  unfold Bk
  have hd : (if j = i then 2 * (dOf j : ℂ) else 0) = conj (if i = j then 2 * (dOf i : ℂ) else 0) := by
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, map_mul, map_natCast, map_ofNat]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, map_zero]
  have hs : ∑ r ∈ range 3031, (wOf r : ℂ) * triB (om k) j i (triAt r) =
      conj (∑ r ∈ range 3031, (wOf r : ℂ) * triB (om k) i j (triAt r)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl; intro r hr
    obtain ⟨h1, h2, h3, -, -, -⟩ := tri_bounds (Finset.mem_range.1 hr)
    rw [map_mul, triB_conj k i j _ h1 h2 h3, map_natCast]
  rw [hd, hs, map_add, map_mul, map_ofNat]

/-! ## The cells and the blocks -/

theorem cellRow_eq {i : Nat} (hi : i < 683) :
    cellRow i = (contribs.filter fun c => c >>> 36 == i).map (· % 2 ^ 36) := by
  have h := List.all_eq_true.1 (cellsOK_eq (i / 57) (by omega)) (i % 57) (List.mem_range.2 (by omega))
  rw [beq_iff_eq] at h
  unfold cellRow
  rw [nthL_eq, h, List.filter_filter]
  have hf : ∀ c ∈ contribs, ((c >>> 36 == 57 * (i / 57) + i % 57) && (c >>> 36 / 57 == i / 57)) =
      (c >>> 36 == i) := by
    intro c _
    rw [Nat.div_add_mod i 57]
    by_cases hx : c >>> 36 = i
    · simp [hx]
    · simp [hx]
  rw [List.filter_congr hf]

theorem cellRow_sum {i : Nat} (hi : i < 683) (F : Nat → ℂ) :
    ((cellRow i).map F).sum = ∑ r ∈ range 3031,
      ((tri6 (triAt r) (wOf r)).map fun c => if c >>> 36 = i then F (c % 2 ^ 36) else 0).sum := by
  rw [cellRow_eq hi, List.map_map, list_sum_filter']
  unfold contribs
  rw [list_sum_flatMap', sum_list_range']
  apply Finset.sum_congr rfl; intro r _
  apply list_sum_congr'; intro c _
  simp only [beq_iff_eq, Function.comp]

theorem ccode_shr {ka ia kb ib w : Nat} (hib : ib < 1024) (hw : w < 2 ^ 21) :
    ccode ka ia kb ib w >>> 36 = ia := by
  unfold ccode
  rw [Nat.shiftRight_eq_div_pow]
  have : (kb + 12 - ka) % 12 < 12 := Nat.mod_lt _ (by norm_num)
  norm_num at hw ⊢
  omega

theorem ccode_mod {ka ia kb ib w : Nat} (hib : ib < 1024) (hw : w < 2 ^ 21) :
    ccode ka ia kb ib w % 2 ^ 36 = ib + 1024 * ((kb + 12 - ka) % 12) + 16384 * w := by
  unfold ccode
  have : (kb + 12 - ka) % 12 < 12 := Nat.mod_lt _ (by norm_num)
  norm_num at hw ⊢
  omega

/-- The entry of the cell `code` at the column `j`, with the coordinates of `ω^e` summed. -/
def Hk (k j code : Nat) : ℂ :=
  if code % 1024 = j then
    3 * ((code / 16384 : Nat) : ℂ) *
      ∑ m ∈ range (cfg (dk k)).n, (pwz (cfg (dk k)) (code / 1024 % 16) m : ℂ) * om k ^ m
  else 0

theorem one_code {k : Nat} (hk : k < 12) (i j : Nat) {ka ia kb ib w : Nat} (hib : ib < 1024)
    (hw : w < 2 ^ 21) :
    (if ccode ka ia kb ib w >>> 36 = i then Hk k j (ccode ka ia kb ib w % 2 ^ 36) else 0) =
      3 * (w : ℂ) * pval (om k) i j (ka, ia, kb, ib) := by
  rw [ccode_shr hib hw, ccode_mod hib hw]
  have he : (kb + 12 - ka) % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have f1 : (ib + 1024 * ((kb + 12 - ka) % 12) + 16384 * w) % 1024 = ib := by omega
  have f2 : (ib + 1024 * ((kb + 12 - ka) % 12) + 16384 * w) / 1024 % 16 = (kb + 12 - ka) % 12 := by omega
  have f3 : (ib + 1024 * ((kb + 12 - ka) % 12) + 16384 * w) / 16384 = w := by omega
  unfold Hk pval pexp
  rw [f1, f2, f3, ← om_red hk he]
  simp only
  by_cases h1 : ia = i
  · by_cases h2 : ib = j
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2), mul_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1), mul_zero]

theorem tri6_sum {k : Nat} (hk : k < 12) (i j : Nat) {r : Nat} (hr : r < 3031) :
    ((tri6 (triAt r) (wOf r)).map fun c => if c >>> 36 = i then Hk k j (c % 2 ^ 36) else 0).sum =
      3 * (wOf r : ℂ) * triB (om k) i j (triAt r) := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := tri_bounds hr
  have hw := wOf_lt r
  unfold tri6 triB pairs6
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [one_code hk i j (by omega) hw, one_code hk i j (by omega) hw, one_code hk i j (by omega) hw,
    one_code hk i j (by omega) hw, one_code hk i j (by omega) hw, one_code hk i j (by omega) hw]
  ring

/-- The entries of the blocks in the coordinates of the kernel checks. -/
theorem Bk_eq {k : Nat} (hk : k < 12) {i : Nat} (hi : i < 683) (j : Nat) :
    Bk k i j = ∑ m ∈ range (cfg (dk k)).n, (Bcg (dk k) m i j : ℂ) * om k ^ m := by
  have hn := (cfgOK_of (dk_mem k)).n_pos
  unfold Bcg
  simp only [Int.cast_add, Int.cast_list_sum, List.map_map, add_mul, Finset.sum_add_distrib]
  have e1 : ∑ m ∈ range (cfg (dk k)).n, ((if i = j ∧ m = 0 then 2 * (dOf i : Int) else 0 : Int) : ℂ) * om k ^ m =
      if i = j then 2 * (dOf i : ℂ) else 0 := by
    rw [Finset.sum_eq_single 0]
    · by_cases h : i = j
      · simp [h]
      · simp [h]
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_range.2 hn) h
  have e2 : ∑ m ∈ range (cfg (dk k)).n, ((cellRow i).map ((Int.cast : Int → ℂ) ∘ fun code =>
        if code % 1024 = j then 3 * ((code / 16384 : Nat) : Int) * pwz (cfg (dk k)) (code / 1024 % 16) m
        else 0)).sum * om k ^ m = ((cellRow i).map (Hk k j)).sum := by
    simp only [← List.sum_map_mul_right]
    rw [← lsum_finset_comm]
    apply list_sum_congr'; intro code _
    unfold Hk
    split_ifs with h
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _
      simp only [Function.comp_apply, ite_eq_left h, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      ring
    · simp only [Function.comp_apply, ite_eq_right h, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  have hs : ∑ r ∈ range 3031, ((tri6 (triAt r) (wOf r)).map fun c =>
      if c >>> 36 = i then Hk k j (c % 2 ^ 36) else 0).sum =
      3 * ∑ r ∈ range 3031, (wOf r : ℂ) * triB (om k) i j (triAt r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r hr
    rw [tri6_sum hk i j (Finset.mem_range.1 hr)]
    ring
  rw [e1, e2, cellRow_sum hi, hs]
  unfold Bk
  exact add_comm _ _

/-! ## The factor and the remainder -/

/-- The entry `(i, t)` of the factor of the block `k`. -/
def Lk (k i t : Nat) : ℂ := ∑ r ∈ range (cfg (dk k)).n, (Lg (dk k) i t r : ℂ) * om k ^ r

/-- The entry `(i, j)` of `Lk Lk*`. -/
def LLk (k i j : Nat) : ℂ := ∑ t ∈ range 683, Lk k i t * conj (Lk k j t)

/-- The remainder `s² Bk - Lk Lk*`. -/
def Rk (k i j : Nat) : ℂ := ((cfg (dk k)).s2 : ℂ) * Bk k i j - LLk k i j

theorem om_pair {k : Nat} (hk : k < 12) {r r' : Nat} (_hr : r < (cfg (dk k)).n) (hr' : r' < (cfg (dk k)).n) :
    om k ^ r * om k ^ (11 * r') =
      ∑ m ∈ range (cfg (dk k)).n, (pwsh (cfg (dk k)) (r + ((cfg (dk k)).n - 1) - r') m : ℂ) * om k ^ m := by
  have hc := cfgOK_of (dk_mem k)
  have h1 := hc.n_pos
  have h2 := hc.n_le
  rw [← pow_add, om_pow_mod]
  unfold pwsh
  rw [show (r + 11 * r') % 12 = (r + ((cfg (dk k)).n - 1) - r' + 13 - (cfg (dk k)).n) % 12 by omega]
  exact om_red hk (Nat.mod_lt _ (by norm_num))

theorem corr_pw (c : Cfg) (hc : CfgOK c) (a b : Nat → Int) (m : Nat) :
    ∑ p ∈ range c.q, pwsh c p m * corrZ c.n a b p =
      ∑ r ∈ range c.n, ∑ r' ∈ range c.n, a r * b r' * pwsh c (r + (c.n - 1) - r') m := by
  unfold corrZ
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r hr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r' hr'
  have hr1 := Finset.mem_range.1 hr
  have hr2 := Finset.mem_range.1 hr'
  have hq := hc.q_eq
  rw [Finset.sum_eq_single (r + (c.n - 1) - r')]
  · have he : r + (c.n - 1) = r + (c.n - 1) - r' + r' := by omega
    rw [ite_eq_left he]; ring
  · intro p _ hp
    have he : ¬(r + (c.n - 1) = p + r') := by omega
    rw [ite_eq_right he, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem Sg_pw {d : Nat} (hd : d ∈ dList) (m i j : Nat) :
    ∑ p ∈ range (cfg d).q, pwsh (cfg d) p m * Sg d p i j =
      ∑ t ∈ range 683, ∑ r ∈ range (cfg d).n, ∑ r' ∈ range (cfg d).n,
        Lg d i t r * Lg d j t r' * pwsh (cfg d) (r + ((cfg d).n - 1) - r') m := by
  unfold Sg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  exact corr_pw (cfg d) (cfgOK_of hd) _ _ m

/-- The entries of `Lk Lk*` in the coordinates of the kernel checks. -/
theorem LL_eq {k : Nat} (hk : k < 12) (i j : Nat) :
    LLk k i j = ∑ m ∈ range (cfg (dk k)).n,
      ((∑ p ∈ range (cfg (dk k)).q, pwsh (cfg (dk k)) p m * Sg (dk k) p i j : Int) : ℂ) * om k ^ m := by
  simp_rw [Sg_pw (dk_mem k)]
  push_cast
  unfold LLk Lk
  simp_rw [map_sum, map_mul, map_intCast, conj_om_pow, Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r hr
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r' hr'
  rw [show (Lg (dk k) i t r : ℂ) * om k ^ r * ((Lg (dk k) j t r' : ℂ) * om k ^ (11 * r')) =
      (Lg (dk k) i t r : ℂ) * (Lg (dk k) j t r' : ℂ) * (om k ^ r * om k ^ (11 * r')) by ring,
    om_pair hk (Finset.mem_range.1 hr) (Finset.mem_range.1 hr'), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  ring

/-- The entries of the remainder in the coordinates of the kernel checks. -/
theorem Rk_eq {k : Nat} (hk : k < 12) {i : Nat} (hi : i < 683) (j : Nat) :
    Rk k i j = ∑ m ∈ range (cfg (dk k)).n, (Rg (dk k) m i j : ℂ) * om k ^ m := by
  unfold Rk Rg
  rw [Bk_eq hk hi, LL_eq hk, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro m _
  push_cast
  ring

theorem LLk_conj (k i j : Nat) : LLk k j i = conj (LLk k i j) := by
  unfold LLk
  rw [map_sum]
  apply Finset.sum_congr rfl; intro t _
  rw [map_mul, Complex.conj_conj, mul_comm]

theorem Rk_conj (k i j : Nat) : Rk k j i = conj (Rk k i j) := by
  unfold Rk
  rw [Bk_conj, LLk_conj, map_sub, map_mul, map_natCast]

end F271
