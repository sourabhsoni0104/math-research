import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset Filter Topology ComplexConjugate
namespace Chromatic

private lemma geom_bound {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) (c : ℂ) (n : ℕ) :
    |∑ i ∈ range n, (c*z^i).re| ≤ ‖c‖ * (2/‖z-1‖) := by
  rw [← Complex.re_sum, ← Finset.mul_sum, geom_sum_eq hne]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_div]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_pow, hz, one_pow, norm_one]
  norm_num

private lemma moment (t : ℂ) (h : -‖t‖/4 ≤ t.re) :
    ‖t‖^2 ≤ 3*‖t‖*t.re - 2*(t^2).re := by
  have h1 := (abs_le.mp (Complex.abs_re_le_norm t)).2
  have h2 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)
  have he := Complex.sq_norm t
  rw [Complex.normSq_apply] at he
  rw [sq t, Complex.mul_re]
  linarith

private lemma one_negative {z c : ℂ} (hz : ‖z‖ = 1) (hi : z.im ≠ 0) (hc : c ≠ 0) :
    ∃ i : ℕ, (c*z^i).re < -‖c‖/4 := by
  have h1 : z ≠ 1 := by intro he; simp [he] at hi
  have h2 : z^2 ≠ 1 := by
    intro he
    rcases sq_eq_one_iff.mp he with he|he <;> simp [he] at hi
  have hn : ‖z^2‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨n, hbig⟩ := exists_nat_gt
    ((3*‖c‖*(‖c‖*(2/‖z-1‖)) + 2*(‖c^2‖*(2/‖z^2-1‖)))/‖c‖^2)
  have hb := (div_lt_iff₀ (by positivity : 0 < ‖c‖^2)).mp hbig
  by_contra! h
  have step (i : ℕ) (_ : i ∈ range n) :
      ‖c‖^2 ≤ 3*‖c‖*(c*z^i).re - 2*(c^2*(z^2)^i).re := by
    have he : ‖c*z^i‖ = ‖c‖ := by rw [norm_mul, norm_pow, hz, one_pow, mul_one]
    have H := moment (c*z^i) (by rw [he]; exact h i)
    rw [he, mul_pow, pow_right_comm z i 2] at H
    exact H
  have hs := Finset.sum_le_sum step
  rw [sum_const, card_range, nsmul_eq_mul, sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hs
  have hupper := (abs_le.mp (geom_bound hz h1 c n)).2
  have hlower := (abs_le.mp (geom_bound hn h2 (c^2) n)).1
  linarith [mul_le_mul_of_nonneg_left hupper (show 0 ≤ 3*‖c‖ by positivity)]

theorem negative_phase {z c : ℂ} (hz : ‖z‖ = 1) (hi : z.im ≠ 0) (hc : c ≠ 0) :
    ∃ᶠ n : ℕ in atTop, (c*z^n).re < -‖c‖/4 := by
  apply frequently_atTop.mpr
  intro N
  have he : ‖c*z^N‖ = ‖c‖ := by rw [norm_mul, norm_pow, hz, one_pow, mul_one]
  have hn : c*z^N ≠ 0 := norm_pos_iff.mp (by rw [he]; exact norm_pos_iff.mpr hc)
  obtain ⟨i, hi'⟩ := one_negative hz hi hn
  rw [he] at hi'
  exact ⟨N+i, Nat.le_add_right _ _, by rw [pow_add, ← mul_assoc]; exact hi'⟩

#print axioms negative_phase

theorem path_growth {z : ℂ} (hi : z.im ≠ 0) (hw : 1 < ‖1-z‖) :
    ∃ n : ℕ, 2 ≤ n ∧ 1 < ‖1 + z/((1-z)^n-1)‖ := by
  let w := 1-z
  let t := conj w / (‖w‖ : ℂ)
  have hp : 0 < ‖w‖ := lt_trans zero_lt_one hw
  have hz : z ≠ 0 := by intro he; simp [he] at hi
  have ht : ‖t‖ = 1 := by
    dsimp [t]
    rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hp.le, div_self hp.ne']
  have hti : t.im ≠ 0 := by
    dsimp [t]
    rw [Complex.div_ofReal_im]
    apply div_ne_zero _ hp.ne'
    simp [w, hi]
  have H := negative_phase ht hti (neg_ne_zero.mpr hz)
  have hb : ∀ᶠ n : ℕ in atTop, 4 < ‖w‖^n :=
    (tendsto_pow_atTop_atTop_of_one_lt hw).eventually (eventually_gt_atTop 4)
  obtain ⟨n, hn, hn2, hn4⟩ := (H.and_eventually ((eventually_ge_atTop 2).and hb)).exists
  refine ⟨n, hn2, ?_⟩
  have hpos : 0 < ‖w‖^n := by linarith
  dsimp [t] at hn
  rw [div_pow, ← map_pow, ← Complex.ofReal_pow, neg_mul, ← mul_div_assoc,
    neg_div, Complex.neg_re, Complex.div_ofReal_re, norm_neg] at hn
  have hstrong : ‖z‖/4 < (z*conj (w^n)).re / ‖w‖^n := by linarith
  have hlarge := (lt_div_iff₀ hpos).mp hstrong
  have hmain : 0 < (z * conj (w^n-1)).re := by
    rw [map_sub, map_one, mul_sub, mul_one, Complex.sub_re]
    nlinarith [Complex.re_le_norm z, norm_pos_iff.mpr hz]
  have hd : w^n-1 ≠ 0 := by intro he; simp [he] at hmain
  have hre : 0 < (z/(w^n-1)).re := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hmain
    rw [Complex.div_re, ← add_div]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr hd)
  change 1 < ‖1 + z/(w^n-1)‖
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.one_re]
  linarith

theorem nonreal_growth {x : ℂ} (hx : x.im ≠ 0) :
    ∃ s n : ℕ, 2 ≤ n ∧ 1 < ‖1 + (x-s)/((1-(x-s))^n-1)‖ := by
  obtain ⟨s, hs⟩ := exists_nat_gt x.re
  refine ⟨s, path_growth (by simpa using hx) ?_⟩
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re]
  linarith

#print axioms nonreal_growth
end Chromatic
