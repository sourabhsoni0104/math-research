module
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-! # Beaton and Britt, Conjecture 6.1(2) (arXiv:2612.16039)

We index both letters and positions from zero. For four values a < b < c < d,
the undashed factors must be ac and bd. The dash permits an empty gap.
The variable p maps a letter to its position, the inverse of one-line notation.
-/
@[expose] public noncomputable section
namespace Lab

variable {n : ℕ}

def contains1324 (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
    (p c).val = (p a).val + 1 ∧ (p d).val = (p b).val + 1 ∧ p c < p b

def contains2413 (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
    (p c).val = (p a).val + 1 ∧ (p d).val = (p b).val + 1 ∧ p d < p a

open scoped Classical in
def avoidCount (n : ℕ) (contains : Equiv.Perm (Fin n) → Prop) : ℕ :=
  (Finset.univ.filter fun p => ¬ contains p).card

def Conjecture : Prop :=
  ∀ n : ℕ, avoidCount n contains1324 = avoidCount n contains2413

end Lab
