# Statement correspondence

[The post](https://mathoverflow.net/questions/487169/on-the-period-of-an-n-1an-1an-2-modulo-n) poses two conjectures and a separate question about complexity. [Lab.Conjecture](Lab/Lab/Statement.lean) is the conjunction of the two conjectures.

```lean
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
```

* Lines 5–8 give the initial conditions and defining recurrence from the post, replacing its index $n$ by $k+2$. The sequence is nonnegative by induction. This justifies the sole new sequence definition `a` and the use of natural numbers. There is no truncating subtraction in the recurrence.
* Line 11 quantifies over all positive natural moduli, including 1.
* Lines 12–13 use [Function.Periodic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Periodic.lean#L43) to require equality at every index after shifting by $t$. Remainder is the canonical representative of the residue. [IsLeast](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Bounds/Defs.lean#L48) requires membership in the set and a lower bound on every member. The disjunction allows either $N$ or $2N$ as the minimum.
* Line 14 samples the very same sequence at $2k$ and requires minimum $N$ for odd $N$. This is the second conjecture, with no restriction to primes or to a bounded range.
* The private notation `u N k` in [Main.lean](Lab/Lab/Main.lean) casts $a_k$ into Mathlib's `ZMod N` to carry out ring calculations. `ZMod.natCast_eq_natCast_iff'` connects these calculations to remainder equality in the frozen statement.

The [SHA-256 digest](runs/checks/statement.sha256) was recorded before the proof was written. [Verify.lean](Verify.lean) checks the positive theorem explicitly and also checks the period equivalence for all positive moduli.
