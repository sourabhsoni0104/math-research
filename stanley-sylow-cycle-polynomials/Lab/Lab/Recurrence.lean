module
public import Lab.Statement
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring

/-! # Degrees, leading coefficients and congruences for the recurrence -/

public section
namespace Lab
open Polynomial

private theorem step_monic {p k : ℕ} (hp : p.Prime)
    (hm : (cycles p k).Monic) (hd : (cycles p k).natDegree = p ^ k) :
    (layer p k).Monic := by
  apply (hm.pow _).add_of_left
  apply degree_lt_degree
  rw [natDegree_C, natDegree_pow, hd]
  exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos k)

theorem cycle_props {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (cycles p k).Monic ∧ (cycles p k).natDegree = p ^ k ∧
    constantCoeff (cycles p k) = 0 ∧
    C ((p - 1 : ℕ) : ℤ) ∣ cycles p k - X ^ (p ^ k) := by
  induction k with
  | zero => simp [cycles, monic_X]
  | succ k ih =>
    obtain ⟨hm, hd, hc, hr⟩ := ih
    have hl := step_monic hp hm hd
    change (cycles p k * layer p k).Monic ∧
      (cycles p k * layer p k).natDegree = _ ∧ constantCoeff (cycles p k * layer p k) = _ ∧
      C ((p - 1 : ℕ) : ℤ) ∣ cycles p k * layer p k - X ^ (p ^ (k + 1))
    refine ⟨hm.mul hl, ?_, by rw [map_mul, hc, zero_mul], ?_⟩
    · rw [hm.natDegree_mul hl, layer, natDegree_add_C, natDegree_pow, hd,
          pow_succ, mul_comm (p ^ k), add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hp.one_lt.le]
    · have h := hr.trans (sub_dvd_pow_sub_pow (cycles p k) (X ^ (p ^ k)) p)
      rw [layer, pow_succ p k, pow_mul, mul_add, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le,
          add_sub_right_comm, map_mul]
      exact dvd_add h (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

theorem layer_props {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (k : ℕ) :
    (layer p k).Monic ∧ (layer p k).natDegree = (p - 1) * p ^ k ∧
    ∃ H : ℤ[X], layer p k = X ^ ((p - 1) * p ^ k) + C ((p - 1 : ℕ) : ℤ) * H ∧
      Odd (H.coeff 0) := by
  obtain ⟨hm, hd, hc, hr⟩ := cycle_props hp k
  refine ⟨step_monic hp hm hd, by rw [layer, natDegree_add_C, natDegree_pow, hd], ?_⟩
  have hn : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpk := pow_pos hp.pos k
  obtain ⟨J, hJ⟩ := hr.trans (sub_dvd_pow_sub_pow (cycles p k) (X ^ (p ^ k)) (p - 1))
  have hj0 := congrArg constantCoeff hJ
  rw [map_sub, map_pow, hc, zero_pow hn.ne', map_pow, map_pow,
      show constantCoeff (X : ℤ[X]) = 0 by simp, zero_pow hpk.ne', zero_pow hn.ne',
      sub_zero, map_mul, constantCoeff_apply, coeff_C_zero] at hj0
  have hz := (mul_eq_zero.mp hj0.symm).resolve_left (by exact_mod_cast hn.ne')
  refine ⟨J + C ((p : ℤ) ^ (p ^ k - 1)), ?_, ?_⟩
  · rw [layer, mul_comm (p - 1) (p ^ k), pow_mul, mul_add, ← hJ, map_mul]
    ring
  · rw [← constantCoeff_apply, map_add, hz, zero_add, constantCoeff_apply, coeff_C_zero]
    exact ((Int.odd_natCast p).mpr (hp.odd_of_ne_two h2)).pow

end Lab
