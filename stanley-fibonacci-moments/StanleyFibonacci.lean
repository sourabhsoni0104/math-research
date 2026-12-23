import Std

/-!
The forced-column lemma in the proof of Stanley's Conjecture 5.6.
Check with Lean 4.36.0: lean StanleyFibonacci.lean
Indices are zero-based. A prefix of length n includes precisely indices i < n.
-/
namespace StanleyFibonacci

/-- A finite sum whose summand can use the proof that its index is in range. -/
private def boundedSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => boundedSum n (fun i => f i.castSucc) + f (Fin.last n)

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixSum f n + f n

private theorem boundedSum_prefix (f : Nat → Nat) (n : Nat) :
    boundedSum n (fun i => f i.val) = prefixSum f n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + f n) ih

/-- W(q) = F(k+q), where F(1), ..., F(k) are ones.
At q > 0 there are k-q initial ones when q < k, and all remaining
predecessors are W(i) with q-k ≤ i < q. Natural subtraction truncates at zero. -/
def weight (k : Nat) : (q : Nat) → Nat
  | 0 => 1
  | n + 1 => k - (n+1) + boundedSum (n+1) (fun i =>
      if n+1-k ≤ i.val then weight k i.val else 0)
termination_by q => q
decreasing_by exact i.isLt

private theorem prefix_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    prefixSum f a ≤ prefixSum f b := by
  induction b with
  | zero => have : a = 0 := by omega
            simp [this]
  | succ b ih =>
    by_cases he : a = b+1
    · simp [he]
    · have := ih (by omega)
      simp only [prefixSum]
      omega

private theorem prefix_tail (f : Nat → Nat) (a b : Nat) (hab : a ≤ b) :
    prefixSum (fun i => if a ≤ i then f i else 0) b + prefixSum f a = prefixSum f b := by
  induction b with
  | zero => have : a = 0 := by omega
            simp [this, prefixSum]
  | succ b ih =>
    by_cases h : a ≤ b
    · have := ih h
      simp [prefixSum, h]
      omega
    · have he : a = b+1 := by omega
      have hz : ∀ m, m ≤ a → prefixSum (fun i => if a ≤ i then f i else 0) m = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m im =>
          simp [prefixSum, im (by omega), show ¬ a ≤ m by omega]
      rw [hz (b+1) (by omega), Nat.zero_add, he]

/-- The exact interval-sum recurrence, including the initial segment. -/
theorem weight_balance (k n : Nat) :
    weight k (n+1) + prefixSum (weight k) (n+1-k) =
      k-(n+1) + prefixSum (weight k) (n+1) := by
  rw [weight]
  rw [boundedSum_prefix (fun i => if n+1-k ≤ i then weight k i else 0)]
  have := prefix_tail (weight k) (n+1-k) (n+1) (by omega)
  omega

private theorem two_predecessors {k : Nat} (hk : 2 ≤ k) (n : Nat) :
    weight k n + weight k (n+1) ≤ weight k (n+1+1) := by
  have h := weight_balance k (n+1)
  have m := prefix_mono (weight k) (a := n+1+1-k) (b := n) (by omega)
  simp only [prefixSum] at h
  omega

theorem prefix_lt_next {k : Nat} (hk : 2 ≤ k) (n : Nat) :
    prefixSum (weight k) n < weight k (n+1) := by
  induction n with
  | zero =>
    have h := weight_balance k 0
    simp [show 1-k = 0 by omega, prefixSum, weight] at h ⊢
    omega
  | succ n ih =>
    have h := two_predecessors hk n
    simp only [prefixSum]
    omega

def selected (w : Nat → Nat) (bits : Nat → Bool) (i : Nat) : Nat :=
  if bits i then w i else 0

private theorem split_bits (w : Nat → Nat) (bits : Nat → Bool) (n : Nat) :
    prefixSum (selected w bits) n + prefixSum (selected w (fun i => !(bits i))) n = prefixSum w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases he : bits n <;> simp only [prefixSum, selected, he, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] at * <;> omega

private theorem term_le_prefix (f : Nat → Nat) {p n : Nat} (hp : p < n) :
    f p ≤ prefixSum f n := by
  have := prefix_mono f (a := p+1) (b := n) (by omega)
  simp only [prefixSum] at this
  omega

/-- If a high row leads by W(q) after column q and the lower-weight
columns eventually close this gap, every column q-k < p < q is forced. -/
theorem forced_column {k q p : Nat} (hk : 2 ≤ k) (hq : k ≤ q)
    (hlo : q-k < p) (hhi : p < q) (high low : Nat → Bool)
    (closeGap : weight k q + prefixSum (selected (weight k) high) q =
      prefixSum (selected (weight k) low) q) :
    high p = false ∧ low p = true := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  have bal := weight_balance k n
  have mono := prefix_mono (weight k) (a := n+1-k) (b := j) (by omega)
  have bound := prefix_lt_next hk j
  have split := split_bits (weight k) low (n+1)
  have hi := term_le_prefix (selected (weight k) high) hhi
  have lo := term_le_prefix (selected (weight k) (fun i => !(low i))) hhi
  cases eh : high (j+1) <;> cases el : low (j+1) <;>
    simp [selected, eh, el] at hi lo ⊢ <;> simp only [Nat.succ_eq_add_one] at * <;> omega


/-- An initial-segment weight exceeds the sum of every smaller weight. -/
theorem initial_gap {k q : Nat} (hq : q < k) :
    prefixSum (weight k) q < weight k q := by
  cases q with
  | zero => simp [prefixSum, weight]
  | succ n =>
    have bal := weight_balance k n
    rw [show n+1-k = 0 by omega] at bal
    change weight k (n+1) + 0 = k-(n+1) + prefixSum (weight k) (n+1) at bal
    omega

private theorem weight_nondecreasing {k : Nat} (hk : 2 ≤ k) (p : Nat) :
    weight k p ≤ weight k (p+1) := by
  cases p with
  | zero =>
    have h := initial_gap (k := k) (q := 1) (by omega)
    exact Nat.le_of_lt (show weight k 0 < weight k 1 by simpa [prefixSum] using h)
  | succ n => exact Nat.le_trans (Nat.le_add_left _ _) (two_predecessors hk n)

theorem prefix_lt_double {k : Nat} (hk : 2 ≤ k) (p : Nat) :
    prefixSum (weight k) p < 2 * weight k p := by
  cases p with
  | zero => simp [prefixSum, weight]
  | succ n =>
    have h := prefix_lt_next hk n
    have m := weight_nondecreasing hk n
    simp only [prefixSum]
    omega

/-- At a decision column of weight W(p), a high 1 and a low 0
would leave a gap too large for the remaining columns to close. -/
theorem decision_column {k : Nat} (hk : 2 ≤ k) (p : Nat) (high low : Nat → Bool)
    (closeGap : weight k p + prefixSum (selected (weight k) high) (p+1) =
      prefixSum (selected (weight k) low) (p+1)) :
    high p = false ∨ low p = true := by
  have split := split_bits (weight k) low p
  have bound := prefix_lt_double hk p
  cases eh : high p <;> cases el : low p <;>
    simp <;> simp [prefixSum, selected, eh, el] at closeGap <;> omega

end StanleyFibonacci
