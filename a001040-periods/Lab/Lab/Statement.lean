import Mathlib

namespace Lab

def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => (k + 1) * a (k + 1) + a k

def Conjecture : Prop :=
  ∀ N : ℕ, 0 < N →
    (IsLeast {t : ℕ | 0 < t ∧ Function.Periodic (fun k : ℕ => a k % N) t} N ∨
     IsLeast {t : ℕ | 0 < t ∧ Function.Periodic (fun k : ℕ => a k % N) t} (2 * N)) ∧
    (Odd N → IsLeast {t : ℕ | 0 < t ∧ Function.Periodic (fun k : ℕ => a (2 * k) % N) t} N)

end Lab
