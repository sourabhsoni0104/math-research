module
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Sun's truncated determinant, equation (5.1), and Conjecture 5.6(ii) -/
@[expose] public noncomputable section
namespace Lab

/-- The indices 2 through n-2 in equation (5.1) are represented by i+2. -/
def truncated (n : ℕ) : Matrix (Fin (n - 3)) (Fin (n - 3)) ℤ :=
  Matrix.of fun i j =>
    let x : ℤ := (i.val : ℤ) + 2
    let y : ℤ := (j.val : ℤ) + 2
    jacobiSym (x ^ 2 + 5 * x * y + 5 * y ^ 2) n

/-- Sun, Problems and results on determinants involving Legendre symbols, p. 23. -/
def Conjecture : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    (n % 20 = 11 ∨ n % 20 = 19 ∨ (n % 60 = 9 ∧ 69 < n)) →
    jacobiSym (truncated n).det n = 0

end Lab
