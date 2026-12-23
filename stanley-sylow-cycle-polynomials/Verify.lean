import Lab.Main
import Mathlib.Tactic.Ring

/-! An independent statement using Stanley's original start at index one. -/

open Polynomial

theorem stanley {r : ℕ} (hr : r.Prime) (h₂ : r ≠ 2) (h₅ : r ≠ 5)
    (f : ℕ → ℤ[X])
    (start : f 1 = X ^ r + C ((r : ℤ) - 1) * X)
    (step : ∀ j : ℕ, 1 ≤ j →
      f (j + 1) = f j * (f j ^ (r - 1) + C (((r : ℤ) - 1) * (r : ℤ) ^ (r ^ j - 1))))
    (k : ℕ) (hk : 1 ≤ k) :
    Irreducible ((f k ^ (r - 1) + C (((r : ℤ) - 1) * (r : ℤ) ^ (r ^ k - 1))).map
      (algebraMap ℤ ℚ)) := by
  have he : f k = Lab.cycles r k := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [start, Lab.cycles, Lab.cycles, pow_zero, Nat.sub_self, pow_zero, mul_one,
          Nat.cast_sub hr.one_lt.le, Nat.cast_one, mul_add, ← pow_succ',
          Nat.sub_add_cancel hr.one_lt.le, mul_comm (X : ℤ[X]) (C _)]
    | succ j hj ih =>
      rw [step j hj, Lab.cycles, ih, Nat.cast_sub hr.one_lt.le, Nat.cast_one]
  have h := Lab.main_theorem r hr h₂ h₅ k
  rw [Lab.layer, Nat.cast_sub hr.one_lt.le, Nat.cast_one, ← he] at h
  exact h

#print Lab.Conjecture
#check Lab.five
#print axioms stanley
#print axioms Lab.five
