import Lab.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Basic

/-! # Weighted stack histories and the three final observations -/
namespace Lab
def walk (s : Bool) : ℕ → Word → (Word → ℤ) → ℤ
  | 0, w, f => f w
  | n+1, w, f => ((grow s w).map fun x => walk s n x f).sum

def base (w : Word) := w.getLast?.getD 0
def ht (w : Word) := w.length - 1
def rootVal (s : Bool) (w : Word) :=
  if s && ht w != 0 then w.headD 0 + 1 else base w + ht w
def aw (f : ℕ → ℤ) (w : Word) : ℤ :=
  if base w = 0 then f (ht w) else 0
def qw (f : ℕ → ℤ) (w : Word) : ℤ :=
  if base w = 0 ∧ ht w ≠ 0 then f (w.headD 0) else 0

def av (s : Bool) (n i : ℕ) (f : ℕ → ℤ) := walk s n [i] (aw f)
def qv (s : Bool) (n i : ℕ) (f : ℕ → ℤ) := walk s n [i] (qw f)
def kv (s : Bool) (n i : ℕ) (f : ℕ → ℤ) := walk s n [i] (fun w => f (rootVal s w))
end Lab
