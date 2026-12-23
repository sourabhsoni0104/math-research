import TwoGroupLowerBound
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Density of finite 2-groups from per-order enumeration

Here is how to obtain the two input estimates on paper. All logarithms in this
paragraph are base 2. Write n = 2^a q < 2^(m+1), with q odd and r = m-a.
The prescribed-Sylow bound gives
g(n) ≤ n^(75 μ(n)+16) g(2^a) g(q), where μ(n) is the largest exponent
in its prime factorization. The factor for the odd Sylow types is at most
g(q) because distinct choices have nonisomorphic direct products.
Since μ(n) ≤ m+1, the logarithm of the overhead is at most 75m² + O(m+1).
Corollary 7.1 of Su and Xia gives log g(2^a) ≤ 2a³/27 + O(a+1).
For odd q their uniform estimate (31), using μ(q) ≤ log(q)/log(3)
and log(q) < r+1, gives log g(q) ≤ (8/243)r³ + O((r+1)^(5/2)).
Since 8/243 < 1/27, this is at most r³/27 plus an absolute constant.
Adding, multiplying by 27, and using 27·75 < 2200 gives LargeDeficitBound.

For r < 2300 there are finitely many (r,q). If Ω(q) counts prime factors
with multiplicity, then 3^Ω(q) ≤ q < 2^(r+1), so Ω(q) ≤ r.
For each fixed q, Proposition 8.9 gives
27 log g(2^a q) ≤ 2a³ - 12a² + 6(Ω(q)-1)a² + O_q(a+1).
The maximum of the finitely many linear error constants, enlarged for the
finitely many initial exceptions and rounded up, gives FixedCofactorBound.

The two inputs below are hypotheses of the Lean derivation. The binary-table
lower bound used to compare them to the total group count is proved locally.

[Su and Xia, Corollary 7.1, Proposition 8.9 and Section 8.7](https://arxiv.org/html/2610.11092v1)
-/

namespace DyadicGroupCount

open Finset Filter
open scoped Topology

/-- Coarse estimate for orders missing many factors of two at a dyadic cutoff.
Section 8.7 of Su and Xia gives this form via the prescribed-Sylow count. -/
def LargeDeficitBound : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ a r q : ℕ, a+r=m → 2300 ≤ r → Odd q → 1 < q → q < 2^(r+1) →
    g (2^a*q)^27 ≤ 2^(2*a^3 + r^3 + 2200*m^2)

/-- Fixed odd cofactors, uniformly over the finite set of possible pairs (r,q).
The numerical form follows from Proposition 8.9 of Su and Xia. -/
def FixedCofactorBound : Prop :=
  ∃ C : ℕ, ∀ a r q : ℕ, r < 2300 → Odd q → 1 < q → q < 2^(r+1) →
    g (2^a*q)^27 * 2^(18*a^2) ≤ 2^(2*a^3 + 6*r*a^2 + C*(a+1))

private theorem large_budget (a r : ℕ) (hr : 2300 ≤ r) :
    2*a^3 + r^3 + 2200*(a+r)^2 + 13*(a+r)^2 ≤ 2*(a+r)^3 := by
  have h := Nat.mul_le_mul_right ((a+r)^2) (show 2213 ≤ r by omega)
  nlinarith only [h, Nat.zero_le (a^2*r), Nat.zero_le (a*r^2)]

private theorem fixed_budget (a r C : ℕ) (hC : C ≤ a) (hr : 26*r ≤ a) :
    2*a^3 + 6*r*a^2 + C*(a+1) + 13*(a+r)^2 ≤ 2*(a+r)^3 + 18*a^2 := by
  have hc := Nat.mul_le_mul_right a hC
  have hcross := Nat.mul_le_mul_right a hr
  have hsq := Nat.mul_le_mul (show 13*r ≤ a by omega) (show r ≤ a by omega)
  have ha : a ≤ a^2 := by cases a <;> nlinarith
  nlinarith only [hC, hc, hcross, hsq, ha, Nat.zero_le (a*r^2), Nat.zero_le (r^3)]

private theorem mixed_pointwise (large : LargeDeficitBound) (fixed : FixedCofactorBound) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 0 < n → n < 2^(m+1) → (¬ ∃ k : ℕ, n = 2^k) →
      g n^27 * 2^(13*m^2) ≤ 2^(2*m^3) := by
  obtain ⟨C, fixed⟩ := fixed
  filter_upwards [large, eventually_ge_atTop (C + 27*2300)] with m large hm
  intro n hn hx hmix
  obtain ⟨a, q, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hq : 1 < q := by
    by_contra! h
    have : q = 1 := by obtain ⟨v, hv⟩ := hodd; omega
    exact hmix ⟨a, by simp [this]⟩
  have ha : a ≤ m := by
    have : 2^a ≤ 2^a*q := Nat.le_mul_of_pos_right _ (by omega)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (this.trans_lt hx)
    omega
  let r := m-a
  have hsum : a+r=m := by dsimp [r]; omega
  have hsmall : q < 2^(r+1) := by
    rw [← hsum, Nat.add_assoc, pow_add] at hx
    exact Nat.lt_of_mul_lt_mul_left hx
  by_cases hr : 2300 ≤ r
  · calc
      _ ≤ 2^(2*a^3+r^3+2200*m^2) * 2^(13*m^2) :=
        Nat.mul_le_mul_right _ (large a r q hsum hr hodd hq hsmall)
      _ ≤ _ := by
        rw [← pow_add, ← hsum]
        exact Nat.pow_le_pow_right (by decide) (large_budget a r hr)
  · have haC : C ≤ a := by omega
    have har : 26*r ≤ a := by omega
    have f := fixed a r q (by omega) hodd hq hsmall
    have hb := fixed_budget a r C haC har
    rw [hsum] at hb
    refine Nat.le_of_mul_le_mul_right (c := 2^(18*a^2)) ?_ (by positivity)
    calc
      _ = (g (2^a*q)^27 * 2^(18*a^2)) * 2^(13*m^2) := Nat.mul_right_comm ..
      _ ≤ 2^(2*a^3 + 6*r*a^2 + C*(a+1)) * 2^(13*m^2) := Nat.mul_le_mul_right _ f
      _ ≤ _ := by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) hb

-- This compares a single mixed order with the verified lower bound for 2-groups.
private theorem compare_mixed {n m : ℕ} (hm : 128 ≤ m)
    (h : g n^27 * 2^(13*m^2) ≤ 2^(2*m^3)) :
    2^(2*m+2) * g n ≤ g (2^m) := by
  let loss := 12*m^2 + 27*(m+1)
  have hb : loss + (2*m+2)*27 ≤ 13*m^2 := by
    dsimp [loss]
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm
    nlinarith
  apply (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
  refine Nat.le_of_mul_le_mul_left (c := 2^loss) ?_ (by positivity)
  calc
    _ = 2^(loss + (2*m+2)*27) * g n^27 := by
      rw [mul_pow, ← pow_mul, pow_add 2 loss ((2*m+2)*27), Nat.mul_assoc]
    _ ≤ g n^27 * 2^(13*m^2) := by
      rw [Nat.mul_comm (g n^27)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)
    _ ≤ 2^(2*m^3) := h
    _ ≤ _ := BinaryTables.cubic_lower_bound m

/-- The two per-order estimates imply a uniform cumulative bound at every sufficiently
large integer cutoff x, with x times the exceptional population bounded by the total. -/
theorem exceptional_count_bound (large : LargeDeficitBound) (fixed : FixedCofactorBound) :
    ∀ᶠ x : ℕ in atTop, x * ((∑ n ∈ Icc 1 x, g n) - twoCount x) ≤ ∑ n ∈ Icc 1 x, g n := by
  classical
  obtain ⟨M, hM⟩ := eventually_atTop.1 (mixed_pointwise large fixed)
  refine eventually_atTop.2 ⟨2^(M+128), fun x hx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  let m := Nat.log 2 x
  have hlo : 2^m ≤ x := Nat.pow_log_le_self _ hxpos.ne'
  have hhi : x < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hbase : M+128 ≤ m := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hx.trans_lt hhi)
    omega
  let s := (Icc 1 x).filter (fun n => ¬ ∃ k : ℕ, n = 2^k)
  have hsum : (∑ n ∈ Icc 1 x, g n) - twoCount x = ∑ n ∈ s, g n := by
    have h := sum_filter_add_sum_filter_not (Icc 1 x) (fun n => ∃ k : ℕ, n = 2^k) g
    change twoCount x + (∑ n ∈ s, g n) = _ at h
    omega
  have hn (n : ℕ) (hn : n ∈ s) : 2^(2*m+2) * g n ≤ g (2^m) := by
    obtain ⟨hi, hnot⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    exact compare_mixed (by omega) (hM m (by omega) n ha (hb.trans_lt hhi) hnot)
  have hcard : s.card ≤ x := by
    simpa [s] using (card_filter_le (s := Icc 1 x) (p := fun n => ¬ ∃ k : ℕ, n = 2^k))
  have hmul : x * s.card ≤ 2^(2*m+2) := by
    calc
      _ ≤ 2^(m+1) * 2^(m+1) := Nat.mul_le_mul hhi.le (hcard.trans hhi.le)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hp : x * (∑ n ∈ s, g n) ≤ g (2^m) := by
    by_cases hem : s = ∅
    · simp [hem]
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hem)
    refine Nat.le_of_mul_le_mul_left (c := s.card) ?_ hpos
    calc
      _ = (x*s.card) * (∑ n ∈ s, g n) := (Nat.mul_left_comm ..).trans (Nat.mul_assoc ..).symm
      _ ≤ 2^(2*m+2) * (∑ n ∈ s, g n) := Nat.mul_le_mul_right _ hmul
      _ = ∑ n ∈ s, 2^(2*m+2) * g n := mul_sum ..
      _ ≤ ∑ _n ∈ s, g (2^m) := sum_le_sum hn
      _ = _ := by simp
  rw [hsum]
  exact hp.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨Nat.succ_le_of_lt (by positivity), hlo⟩))


/-- The published pointwise counting estimates suffice for density one. -/
theorem density_of_enumeration_bounds (large : LargeDeficitBound) (fixed : FixedCofactorBound) :
    Tendsto (fun x : ℕ => (twoCount x : ℝ) / ((∑ n ∈ Icc 1 x, g n : ℕ) : ℝ)) atTop (𝓝 1) := by
  classical
  let T (x : ℕ) := ∑ n ∈ Icc 1 x, g n
  let frac (x : ℕ) := (twoCount x : ℝ) / (T x : ℝ)
  have h_one : 0 < g 1 := by
    by_contra! h
    have hz : g 1 = 0 := by omega
    simpa [hz] using BinaryTables.cubic_lower_bound 0
  have hpos {x : ℕ} (hx : 1 ≤ x) : 0 < T x := by
    exact h_one.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl,hx⟩))
  have hle (x : ℕ) : twoCount x ≤ T x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hlo : ∀ᶠ x in atTop, 0 ≤ 1 - frac x := by
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hp : (0 : ℝ) < T x := by exact_mod_cast hpos hx
    exact sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast hle x))
  have hup : ∀ᶠ x in atTop, 1 - frac x ≤ (x : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1, exceptional_count_bound large fixed] with x hx h
    have hp : (0 : ℝ) < T x := by exact_mod_cast hpos hx
    have hxp : (0 : ℝ) < x := by exact_mod_cast hx
    change x * (T x - twoCount x) ≤ T x at h
    have hcast : (x : ℝ) * ((T x - twoCount x : ℕ) : ℝ) ≤ T x := by exact_mod_cast h
    rw [Nat.cast_sub (hle x)] at hcast
    change 1 - (twoCount x : ℝ) / T x ≤ _
    rw [show 1 - (twoCount x : ℝ) / T x = (T x - twoCount x) / T x by
      rw [sub_div, div_self hp.ne'], ← one_div, div_le_div_iff₀ hp hxp]
    linarith
  have hzero : Tendsto (fun x => 1 - frac x) atTop (𝓝 0) :=
    squeeze_zero' hlo hup (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hfinal := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  simpa [frac, T] using hfinal

theorem sum_of_enumeration_bounds (large : LargeDeficitBound) (fixed : FixedCofactorBound) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) :=
  eventual_of_two_group_density (density_of_enumeration_bounds large fixed)

end DyadicGroupCount
