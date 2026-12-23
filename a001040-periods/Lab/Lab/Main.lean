import Lab.Statement

/-! Periods of A001040 and its even subsequence, MathOverflow 487169. -/

namespace Lab

private def u (N k : ℕ) : ZMod N := a k

private lemma u_zero (N : ℕ) : u N 0 = 0 := by simp [u, a]
private lemma u_one (N : ℕ) : u N 1 = 1 := by simp [u, a]

private lemma step (N k : ℕ) (hk : 0 < k) :
    u N (k + 1) = k * u N k + u N (k - 1) := by
  cases k with
  | zero => omega
  | succ k => simp [u, a]

private lemma u_two (N : ℕ) : u N 2 = 1 := by
  rw [step N 1 (by decide), u_one, u_zero]
  simp

private lemma u_four (N : ℕ) : u N 4 = 10 := by
  rw [step N 3 (by decide), step N 2 (by decide), u_two, u_one]
  norm_num

/-- The two recurrences on either side of the center are identical. -/
private lemma mirror {N : ℕ} (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    u N (N + i) = u N (N - i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [step N N hN, ZMod.natCast_self, zero_mul, zero_add]
  | more i ih ih' =>
    have hl := step N (N - (i + 1)) (by omega)
    rw [show N - (i + 1) + 1 = N - i by omega,
        show N - (i + 1) - 1 = N - (i + 2) by omega,
        Nat.cast_sub (by omega : i + 1 ≤ N), ZMod.natCast_self] at hl
    rw [show N + (i + 2) = N + (i + 1) + 1 by omega,
        step N (N + (i + 1)) (by omega),
        show N + (i + 1) - 1 = N + i by omega,
        ih (by omega), ih' (by omega), Nat.cast_add, ZMod.natCast_self, hl]
    ring

private lemma before_end {N : ℕ} (hN : 0 < N) : u N (2 * N - 1) = 1 := by
  rw [show 2 * N - 1 = N + (N - 1) by omega, mirror hN _ (by omega),
    show N - (N - 1) = 1 by omega, u_one]

private lemma restart {N s : ℕ} (hs : (s : ZMod N) = 0)
    (h0 : u N s = 0) (h1 : u N (s + 1) = 1) :
    Function.Periodic (fun k : ℕ => a k % N) s := by
  intro k
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  change u N (k + s) = u N k
  induction k using Nat.twoStepInduction with
  | zero => rw [zero_add, h0, u_zero]
  | one => rw [add_comm 1, h1, u_one]
  | more k ih ih' =>
    rw [show k + 2 + s = (k + 1 + s) + 1 by omega, step N _ (by omega),
      show k + 1 + s - 1 = k + s by omega, ih', ih, Nat.cast_add, hs, add_zero]
    exact (step N (k + 1) (by omega)).symm

private lemma twice {N : ℕ} (hN : 0 < N) :
    Function.Periodic (fun k : ℕ => a k % N) (2 * N) := by
  have h0 : u N (2 * N) = 0 := by
    rw [two_mul, mirror hN N le_rfl, Nat.sub_self, u_zero]
  apply restart _ h0
  · rw [step N _ (by omega), h0, mul_zero, zero_add, before_end hN]
  · simp

private lemma multiple {N t : ℕ} (hp : Function.Periodic (fun k : ℕ => a k % N) t) :
    N ∣ t := by
  have h (k : ℕ) : u N (k + t) = u N k :=
    (ZMod.natCast_eq_natCast_iff' _ _ N).mpr (hp k)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [zero_add, u_zero] at h0
  rw [add_comm 1, u_one] at h1
  rw [show 2 + t = (t + 1) + 1 by omega, step N _ (by omega), h1,
    Nat.add_sub_cancel, h0, u_two, Nat.cast_add, Nat.cast_one, mul_one, add_zero] at h2
  exact (ZMod.natCast_eq_zero_iff t N).mp (add_right_cancel (h2.trans (zero_add _).symm))

/-- Algebra at four consecutive even indices. No division in the residue ring. -/
private lemma recover {N : ℕ} (t y : ZMod N)
    (hm : (2 * t - 1) * y + 1 = 0) (hp : (2 * t + 1) * y = 1)
    (hq : (2 * t + 3) * (2 * t + 2 + y) + 1 = 10) :
    2 * t = 0 ∧ y = 1 := by
  have ht : 2 * (2 * t) = 0 := by
    linear_combination (1 - 2 * t) * hp + (1 + 2 * t) * hm
  have hz : 2 * t = 0 := by
    linear_combination hq - 2 * hp + hm - (t + 2) * ht
  rw [hz, zero_add, one_mul] at hp
  exact ⟨hz, hp⟩

/-- Sampling alternate terms loses no information about even shifts. -/
theorem even_period_iff {N t : ℕ} (hN : 0 < N) (ht : 0 < t) :
    Function.Periodic (fun k : ℕ => a (2 * k) % N) t ↔
      Function.Periodic (fun k : ℕ => a k % N) (2 * t) := by
  constructor
  · intro hp
    have he (k : ℕ) : u N (2 * (k + t)) = u N (2 * k) :=
      (ZMod.natCast_eq_natCast_iff' _ _ N).mpr (hp k)
    have h0 := he 0
    have h2 := he 1
    have h4 := he 2
    rw [zero_add, mul_zero, u_zero] at h0
    rw [show 2 * (1 + t) = 2 * t + 2 by omega, mul_one, u_two] at h2
    rw [show 2 * (2 + t) = 2 * t + 4 by omega, show 2 * 2 = 4 by rfl, u_four] at h4
    have prev : u N (2 * t - 2) = 1 := by
      have back (k : ℕ) (hk : 0 < k) : u N (2 * k - 2 + 2 * N) = u N (2 * k - 2) :=
        (ZMod.natCast_eq_natCast_iff' _ _ N).mpr (twice hN (2 * k - 2))
      have hv := he (N - 1)
      rw [show 2 * (N - 1 + t) = 2 * t - 2 + 2 * N by omega, back t ht,
          show 2 * (N - 1) = 2 * N - 2 by omega] at hv
      have hend := step N (2 * N - 1) (by omega)
      rw [show 2 * N - 1 + 1 = N + N by omega, mirror hN N le_rfl, Nat.sub_self,
        u_zero, before_end hN, Nat.cast_sub (by omega : 1 ≤ 2 * N),
        show 2 * N - 1 - 1 = 2 * N - 2 by omega] at hend
      rw [hv]
      simp only [Nat.cast_mul, ZMod.natCast_self, mul_zero, Nat.cast_one] at hend
      linear_combination -hend
    have hm := step N (2 * t - 1) (by omega)
    have hy := step N (2 * t) (by omega)
    rw [h0, mul_zero, zero_add] at hy
    rw [show 2 * t - 1 + 1 = 2 * t by omega, h0, ← hy,
        show 2 * t - 1 - 1 = 2 * t - 2 by omega, prev,
        Nat.cast_sub (by omega : 1 ≤ 2 * t), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hm
    have ha := step N (2 * t + 1) (by omega)
    rw [h2, Nat.add_sub_cancel, h0, add_zero, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat] at ha
    have hb := step N (2 * t + 3) (by omega)
    rw [h4, step N (2 * t + 2) (by omega), h2,
      show 2 * t + 2 - 1 = 2 * t + 1 by omega,
      show 2 * t + 3 - 1 = 2 * t + 2 by omega, h2, mul_one] at hb
    push_cast at hb
    obtain ⟨hs, h1⟩ := recover (t : ZMod N) (u N (2 * t + 1)) hm.symm ha.symm hb.symm
    apply restart _ h0 h1
    push_cast
    exact hs
  · intro hp k
    dsimp
    rw [mul_add]
    exact hp (2 * k)

theorem main_theorem : Conjecture := by
  intro N hN
  constructor
  · by_cases h : Function.Periodic (fun k : ℕ => a k % N) N
    · left
      exact ⟨⟨hN, h⟩, fun _ ht => Nat.le_of_dvd ht.1 (multiple ht.2)⟩
    · right
      refine ⟨⟨by omega, twice hN⟩, ?_⟩
      rintro t ⟨ht, hp⟩
      obtain ⟨m, rfl⟩ := multiple hp
      have h2 : 2 ≤ m := by
        by_contra! hm
        interval_cases m
        · simp at ht
        · exact h (by simpa using hp)
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left _ h2
  · intro ho
    refine ⟨⟨hN, (even_period_iff hN hN).mpr (twice hN)⟩, ?_⟩
    rintro t ⟨ht, hp⟩
    exact Nat.le_of_dvd ht ((Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left
      (multiple ((even_period_iff hN ht).mp hp)))

end Lab
