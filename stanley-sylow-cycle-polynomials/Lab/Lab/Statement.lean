module
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # The new factors of Stanley’s cycle polynomials -/
@[expose] public noncomputable section
namespace Lab
open Polynomial

/-- Stanley's Chapter 7, Exercise 4(d), extended to start at X. -/
def cycles (p : ℕ) : ℕ → ℤ[X]
  | 0 => X
  | k + 1 => cycles p k * (cycles p k ^ (p - 1) +
      C (((p - 1 : ℕ) : ℤ) * (p : ℤ) ^ (p ^ k - 1)))

/-- The new factor in the step from k to k + 1. -/
def layer (p k : ℕ) : ℤ[X] :=
  cycles p k ^ (p - 1) + C (((p - 1 : ℕ) : ℤ) * (p : ℤ) ^ (p ^ k - 1))

/-- Richard P. Stanley, Additional Exercises for Enumerative Combinatorics,
Chapter 7, Exercise 4(g), including the initial factor at k = 0. -/
def Conjecture : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ∀ k : ℕ,
    Irreducible ((layer p k).map (algebraMap ℤ ℚ))

end Lab
