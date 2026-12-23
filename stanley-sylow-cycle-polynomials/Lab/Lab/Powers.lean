module
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring.RingNF

/-! # Two exclusions from primality of the successor -/

public section
namespace Lab

private theorem natAbs_num_pow_eq {b : ℚ} {n m : ℕ} (h : b ^ n = (m : ℚ)) :
    b.num.natAbs ^ n = m := by
  simpa only [Rat.num_pow, Rat.num_natCast, Int.natAbs_pow, Int.natAbs_natCast]
    using congrArg (fun r : ℚ => r.num.natAbs) h

theorem noOddPower {p q : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hq : q.Prime)
    (hne : q ≠ 2) (b : ℚ) : b ^ q ≠ ((p - 1 : ℕ) : ℚ) := by
  intro h
  let a := b.num.natAbs
  have ha : a ^ q = p - 1 := natAbs_num_pow_eq h
  have hp₃ : 2 < p := lt_of_le_of_ne hp.two_le h2.symm
  have hsum : a ^ q + 1 = p := by omega
  have ha₁ : 1 < a := by
    by_contra! ha₁
    have hle : a ^ q ≤ 1 := by
      simpa only [one_pow] using Nat.pow_le_pow_left ha₁ q
    omega
  have hdiv : a + 1 ∣ p := by
    rw [← hsum]
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, one_pow] using
      (hq.odd_of_ne_two hne).add_dvd_pow_add_pow (a : ℤ) 1
  have hlt : a < a ^ q := calc
    a = a ^ 1 := (pow_one a).symm
    _ < a ^ q := Nat.pow_lt_pow_right ha₁ hq.one_lt
  have heq := (Nat.prime_def_lt.mp hp).2 (a + 1) (by omega) hdiv
  omega

theorem noFour {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (b : ℚ) : 4 * b ^ 4 ≠ ((p - 1 : ℕ) : ℚ) := by
  intro h
  have hscaled : (2 * b) ^ 4 = ((4 * (p - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← h]
    ring
  have hpow : (2 * b).num.natAbs ^ 4 = 4 * (p - 1) := natAbs_num_pow_eq hscaled
  have heven : 2 ∣ (2 * b).num.natAbs := Nat.prime_two.dvd_of_dvd_pow <| by
    rw [hpow]
    exact ⟨2 * (p - 1), by ring⟩
  obtain ⟨k, hk⟩ := heven
  have hcancel : 4 * (4 * k ^ 4) = 4 * (p - 1) := calc
    _ = (2 * k) ^ 4 := by ring
    _ = _ := hk ▸ hpow
  have hkpow := Nat.mul_left_cancel (by decide : 0 < 4) hcancel
  have hp₃ : 2 < p := lt_of_le_of_ne hp.two_le h2.symm
  have hsum : 4 * k ^ 4 + 1 = p := by omega
  have hk₀ : k ≠ 0 := by
    intro hzero
    simp [hzero] at hsum
    omega
  have hk₁ : k ≠ 1 := by
    intro hone
    apply h5
    simpa [hone] using hsum.symm
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  rw [hm] at hsum
  -- Sophie Germain factorization with k = 2 + m.
  let u := 2 * (2 + m) * (1 + m) + 1
  let v := 2 * (2 + m) * (3 + m) + 1
  have hfactor : u * v = p := by
    rw [← hsum]
    dsimp [u, v]
    ring
  have hu : 1 < u :=
    Nat.succ_lt_succ (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  have hv : 1 < v :=
    Nat.succ_lt_succ (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  have hlt : u < p := calc
    u = u * 1 := (Nat.mul_one u).symm
    _ < u * v := Nat.mul_lt_mul_of_pos_left hv (by omega)
    _ = p := hfactor
  have heq := (Nat.prime_def_lt.mp hp).2 u hlt ⟨v, hfactor.symm⟩
  omega

end Lab
