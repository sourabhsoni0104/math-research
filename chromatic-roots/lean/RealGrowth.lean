import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Chromatic

/- At q = 1 + u, R consists of the ratios of available unshifted networks.
   A vanishing denominator is itself a witness and is excluded here. -/
structure Ratios (u : ℝ) (R : ℝ → Prop) : Prop where
  path : R (-(u / (1-u)))
  parallel : ∀ {x y}, R x → R y → R (x*y)
  series : ∀ {x}, R x → 2*x + u - 1 ≠ 0 ∧ R ((x^2 + u)/(2*x + u - 1))

private lemma below (u x : ℝ) (hx : x < 1) {R : ℝ → Prop}
    (h : Ratios u R) (bd : ∀ y, R y → |y| ≤ 1) (hr : R x) : 2*x + u - 1 < 0 := by
  obtain ⟨hne, hser⟩ := h.series hr
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  have hh := (div_le_iff₀ hgt).mp (abs_le.mp (bd _ hser)).2
  nlinarith [sq_pos_of_pos (show 0 < 1-x by linarith)]

private lemma small (u a : ℝ) (hu : 5/27 < u) (hu' : u < 1/2)
    (ha : u/(1-u) ≤ a) (hb : 2*a + u - 1 < 0) :
    a^4 + 2*a^2 + 2*u < 1 := by
  have hp : 0 < 1-u := by linarith
  have ha0 : 0 ≤ a := le_trans (div_nonneg (by linarith) hp.le) ha
  by_cases ht : a ≤ 2/5
  · have h1 := (div_le_iff₀ hp).mp (ha.trans ht)
    have h2 := pow_le_pow_left₀ ha0 ht 2
    have h4 := pow_le_pow_left₀ ha0 ht 4
    linarith
  · have ht' : a ≤ 1/2 := by linarith
    have h2 := pow_le_pow_left₀ ha0 ht' 2
    have h4 := pow_le_pow_left₀ ha0 ht' 4
    linarith

private lemma increment (u a : ℝ) (hu : 5/27 < u) (ha : 0 ≤ a)
    (hd : 0 < 1-u-2*a^2) :
    a + (u - 5/27) ≤ (a^4 + u)/(1-u-2*a^2) := by
  apply (le_div_iff₀ hd).mpr
  have hc : 0 ≤ (a+1)*(a-1/3)^2*(a+5/3) := by positivity
  have hw : 0 ≤ (u-5/27)*(a+u+2*a^2) := by
    have : 0 < u := by linarith
    exact mul_nonneg (by linarith) (by positivity)
  linarith

theorem real_growth {u : ℝ} (hu : 5/27 < u) (hu' : u < 1/2)
    {R : ℝ → Prop} (h : Ratios u R) : ∃ y, R y ∧ 1 < |y| := by
  by_contra! bd
  have hp : 0 < 1-u := by linarith
  have ha0 : 0 < u/(1-u) := div_pos (by linarith) hp
  have iter : ∀ n : ℕ, ∃ a : ℝ, R (-a) ∧ a < 1 ∧
      u/(1-u) + n*(u-5/27) ≤ a := by
    intro n
    induction n with
    | zero =>
      exact ⟨_, h.path, (div_lt_one hp).mpr (by linarith), by simp⟩
    | succ n ih =>
      obtain ⟨a, hr, halt, hn⟩ := ih
      have ha : u/(1-u) ≤ a := by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
          (show 0 ≤ u-5/27 by linarith)]
      have ha' := ha0.trans_le ha
      have hrsq : R (a^2) := by simpa [sq] using h.parallel hr hr
      have hd : 0 < 1-u-2*a^2 := by
        linarith [below u (a^2) (by nlinarith) h bd hrsq]
      let b := (a^4+u)/(1-u-2*a^2)
      have hrb : R (-b) := by
        have he : -b = ((a^2)^2 + u)/(2*a^2 + u - 1) := by
          dsimp [b]
          rw [show 2*a^2+u-1 = -(1-u-2*a^2) by ring, div_neg, ← pow_mul]
        rw [he]
        exact (h.series hrsq).2
      have hlt : b < 1 := by
        have hle : b ≤ 1 := by linarith [(abs_le.mp (bd _ hrb)).1]
        apply lt_of_le_of_ne hle
        intro heq
        rw [heq] at hrb
        have hra : R a := by simpa using h.parallel hr hrb
        have hsmall := small u a hu hu' ha (below u a halt h bd hra)
        have : b < 1 := (div_lt_one hd).mpr (by linarith)
        exact this.ne heq
      refine ⟨b, hrb, hlt, ?_⟩
      push_cast
      dsimp [b]
      linarith [increment u a hu ha'.le hd]
  obtain ⟨n, hn⟩ := exists_nat_gt (1/(u-5/27))
  obtain ⟨a, _, ha, hb⟩ := iter n
  linarith [(div_lt_iff₀ (show 0 < u-5/27 by linarith)).mp hn]

#print axioms real_growth
end Chromatic
