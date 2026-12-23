import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Range
import Mathlib.Data.List.Pairwise

/-! # Beaton and Britt, Conjecture 6.1(1), arXiv:2612.16039, p. 18

The letters are numbered from zero. For an adjacent low/high pair y,d, look
for two intervening values a > b with y < b < a < d. With split false the
two witnesses precede the pair in descending order. With split true the
smaller witness follows the pair. Reading backwards reverses the pattern.
-/
namespace Lab

abbrev Word := List ℕ

def Bad (split : Bool) (lo hi : ℕ) (l r : Word) : Prop :=
  if split then ∃ a ∈ l, ∃ b ∈ r, lo < b ∧ b < a ∧ a < hi
  else ∃ u v w : Word, ∃ a b : ℕ,
    l = u ++ a :: v ++ b :: w ∧ lo < b ∧ b < a ∧ a < hi

def Avoid (split before : Bool) (p : Word) : Prop :=
  ∀ (l r : Word) (lo hi : ℕ),
    p = l ++ (if before then hi :: lo :: r else lo :: hi :: r) →
    ¬ Bad split lo hi l r

open scoped Classical in
noncomputable def countAvoid (n : ℕ) (split before : Bool) : ℕ :=
  (((List.range n).permutations).filter fun w =>
    decide (Avoid split before (if before then w.reverse else w))).length

/-- The four counts in order are 2-14-3, 2-41-3, 14-2-3 and 3-2-14. -/
def Conjecture : Prop :=
  ∀ n : ℕ, countAvoid n true true = countAvoid n true false ∧
    countAvoid n true false = countAvoid n false true ∧
    countAvoid n false true = countAvoid n false false

end Lab
