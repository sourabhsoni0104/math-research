module
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # A binomial criterion with both signs, and the exceptional quadratic step -/

public section
namespace Lab
open Polynomial AdjoinRoot

private theorem bothSigns {K : Type} [Field K] {n : ℕ} (hn : n ≠ 0) {a : K}
    (ha : ∀ q : ℕ, q.Prime → ∀ b : K, (b ^ q) ^ 2 ≠ a ^ 2) :
    Irreducible (X ^ n - C a) := by
  induction n using induction_on_primes generalizing K a with
  | zero => contradiction
  | one => simpa using irreducible_X_sub_C a
  | prime_mul p n hp ih =>
    have ir := irreducible_X_pow_sub_C_of_prime hp (a := a) fun b hb =>
      ha p hp b (congrArg (· ^ 2) hb)
    rw [mul_comm]
    apply irreducible_X_pow_mul_sub_C ir
    have := Fact.mk ir
    apply ih (right_ne_zero_of_mul hn)
    intro q hq b hb
    apply ha q hq (Algebra.norm K b)
    rw [← map_pow, ← map_pow, hb, map_pow, norm_root_X_pow_sub_C hp.ne_zero,
        mul_pow, ← pow_mul, mul_comm p, pow_mul]
    simp

private theorem quadraticRepr (a : ℚ) (y : AdjoinRoot (X ^ 2 - C a)) :
    ∃ u v : ℚ, y = of (X ^ 2 - C a) u + of (X ^ 2 - C a) v * root (X ^ 2 - C a) := by
  let f := X ^ 2 - C a
  have hx : root f ^ 2 = of f a := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_pow, mk_X, mk_C] using
      (show mk f (X ^ 2 - C a) = 0 from mk_self)
  induction y using AdjoinRoot.induction_on with
  | ih g =>
    induction g using Polynomial.induction_on with
    | C u => exact ⟨u, 0, by simp⟩
    | add g h hg hh =>
      obtain ⟨u, v, hu⟩ := hg
      obtain ⟨s, t, hs⟩ := hh
      exact ⟨u + s, v + t, by rw [map_add, hu, hs, map_add, map_add]; ring⟩
    | monomial n c ih =>
      obtain ⟨u, v, hu⟩ := ih
      refine ⟨v * a, u, ?_⟩
      rw [pow_succ X n, ← mul_assoc, map_mul, hu, mk_X, map_mul]
      change (of f u + of f v * root f) * root f = of f v * of f a + of f u * root f
      rw [← hx]
      ring

private theorem exceptional {K : Type} [Field K] (i : ℚ →+* K)
    (m : ℚ) (hm : 0 < m) (z : K) (hz : z ^ 2 = i (-m))
    (u v : ℚ) (hy : (i u + i v * z) ^ 2 = z) : 4 * u ^ 4 = m := by
  have eq : i (u ^ 2 + v ^ 2 * (-m)) = i (1 - 2 * u * v) * z := by
    rw [map_add, map_mul, map_pow, map_pow, ← hz, map_sub, map_mul, map_mul,
        map_one, map_ofNat]
    linear_combination hy
  have hv : 1 - 2 * u * v = 0 := by
    by_contra h
    have he : i ((u ^ 2 + v ^ 2 * (-m)) / (1 - 2 * u * v)) = z := by
      rw [map_div₀, eq, mul_div_cancel_left₀ _ ((map_ne_zero_iff i i.injective).mpr h)]
    rw [← he, ← map_pow] at hz
    have := i.injective hz
    exact (not_lt_of_ge (sq_nonneg _) (this.trans_lt (neg_neg_of_pos hm)))
  rw [hv, map_zero, zero_mul] at eq
  have hu := i.injective (eq.trans (map_zero i).symm)
  linear_combination 4 * u ^ 2 * hu - m * (2 * u * v + 1) * hv


theorem binomial {n : ℕ} (hn : n ≠ 0) (even : Even n) {m : ℚ} (hm : 0 < m)
    (oddPower : ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ b : ℚ, b ^ q ≠ m)
    (four : ∀ b : ℚ, 4 * b ^ 4 ≠ m) : Irreducible (X ^ n - C (-m)) := by
  obtain ⟨d, hd⟩ := even
  rw [hd, ← mul_two]
  have ir := irreducible_X_pow_sub_C_of_prime Nat.prime_two (a := -m)
    fun b he => (not_lt_of_ge (sq_nonneg b) (he.trans_lt (neg_neg_of_pos hm)))
  apply irreducible_X_pow_mul_sub_C ir
  have := Fact.mk ir
  apply bothSigns (by omega)
  intro q hq y hy
  let f := X ^ 2 - C (-m)
  by_cases h : q = 2
  · subst q
    have hx : root f ^ 2 = of f (-m) := by
      apply sub_eq_zero.mp
      simpa only [map_sub, map_pow, mk_X, mk_C] using
        (show mk f (X ^ 2 - C (-m)) = 0 from mk_self)
    obtain ⟨u, v, he⟩ := quadraticRepr (-m) y
    rw [he] at hy
    apply four u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with e | e
    · exact exceptional (of f) m hm (root f) hx u v e
    · apply exceptional (of f) m hm (-root f) (by rw [neg_sq, hx]) u (-v)
      rw [map_neg, neg_mul_neg]
      exact e
  · have hv : ((Algebra.norm ℚ y) ^ q) ^ 2 = m ^ 2 := by
      rw [← map_pow, ← map_pow, hy, map_pow, norm_root_X_pow_sub_C (by decide)]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with e | e
    · exact oddPower q hq h _ e
    · apply oddPower q hq h (-Algebra.norm ℚ y)
      rw [(hq.odd_of_ne_two h).neg_pow, e, neg_neg]

end Lab
