module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # A divisibility constraint from resultants at the prime two -/

public section
namespace Lab

open Polynomial

theorem degree_constraints {p k : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {A B H : ℤ[X]}
    (ha : A.Monic) (hb : B.Monic)
    (he : A * B = X ^ ((p - 1) * p ^ k) + C (((p - 1 : ℕ) : ℤ)) * H)
    (ho : Odd (H.coeff 0)) :
    p ^ k ∣ A.natDegree ∧
      A.natDegree * (p - 1).factorization 2 =
        (p - 1) * p ^ k * (A.coeff 0).natAbs.factorization 2 := by
  let n := p - 1
  let D := n * p ^ k
  let v := n.factorization 2
  change A * B = X ^ D + C (n : ℤ) * H at he
  have hn : 0 < n := Nat.sub_pos_of_lt hp.one_lt
  have hD : 0 < D := Nat.mul_pos hn (pow_pos hp.pos k)
  have htwo : 2 ∣ n := even_iff_two_dvd.mp (hp.even_sub_one h2)
  have hv : 0 < v := Nat.prime_two.factorization_pos_of_dvd hn.ne' htwo
  -- Reduction modulo two preserves the degree of the monic product.
  have hcast : ((n : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast htwo)
  have hmap : (A * B).map (Int.castRingHom (ZMod 2)) = X ^ D := by
    rw [he, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_mul, map_C]
    change X ^ D + C ((n : ℤ) : ZMod 2) * _ = _
    rw [hcast, C_0, zero_mul, add_zero]
  have hdeg : A.natDegree + B.natDegree = D := by
    simpa only [(ha.mul hb).natDegree_map, ha.natDegree_mul hb, natDegree_X_pow] using
      congrArg Polynomial.natDegree hmap
  -- All of the valuation comes from n.
  have hconstant : A.coeff 0 * B.coeff 0 = (n : ℤ) * H.coeff 0 := by
    simpa [coeff_X_pow, hD.ne] using
      congrArg (fun P : ℤ[X] => P.coeff 0) he
  have habs : (A.coeff 0).natAbs * (B.coeff 0).natAbs = n * (H.coeff 0).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hconstant
  have hh₀ : (H.coeff 0).natAbs ≠ 0 := by
    intro h
    exact ho.natAbs.not_two_dvd_nat (by rw [h]; exact dvd_zero 2)
  have hab₀ : (A.coeff 0).natAbs * (B.coeff 0).natAbs ≠ 0 :=
    habs.symm ▸ mul_ne_zero hn.ne' hh₀
  have ha₀ := left_ne_zero_of_mul hab₀
  have hb₀ := right_ne_zero_of_mul hab₀
  have hval : (A.coeff 0).natAbs.factorization 2 + (B.coeff 0).natAbs.factorization 2 = v := by
    simpa only [Nat.factorization_mul ha₀ hb₀, Nat.factorization_mul hn.ne' hh₀,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd ho.natAbs.not_two_dvd_nat,
      add_zero, v] using congrArg (fun m : ℕ => m.factorization 2) habs
  -- Take the resultant with each factor in turn.
  have valuation_le {P Q : ℤ[X]}
      (hPQ : P * Q = X ^ D + C (n : ℤ) * H) (hdegPQ : P.natDegree + Q.natDegree = D)
      (hP₀ : (P.coeff 0).natAbs ≠ 0) :
      P.natDegree * v ≤ D * (P.coeff 0).natAbs.factorization 2 := by
    have hreplace : C (n : ℤ) * (-H) + P * Q = X ^ D := by
      rw [hPQ, mul_neg, add_left_comm, neg_add_cancel, add_zero]
    have hres := resultant_add_mul_right P (C (n : ℤ) * (-H)) Q P.natDegree D
      (by simpa only [add_comm] using hdegPQ.le) le_rfl
    rw [hreplace, resultant_X_pow_right _ _ _ le_rfl, resultant_C_mul_right] at hres
    have hdvd : n ^ P.natDegree ∣ (P.coeff 0).natAbs ^ D := by
      refine ⟨(P.resultant (-H) P.natDegree D).natAbs, ?_⟩
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
        one_pow, one_mul, Int.natAbs_natCast] using congrArg Int.natAbs hres
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hn.ne')
      (pow_ne_zero _ hP₀)).2 hdvd 2
    simpa only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id, v] using hle
  -- The two lower bounds add to the exact total.
  have hleA := valuation_le he hdeg ha₀
  have hleB := valuation_le (by rw [mul_comm B A, he]) (by rw [add_comm, hdeg]) hb₀
  have hsum :
      D * (A.coeff 0).natAbs.factorization 2 + D * (B.coeff 0).natAbs.factorization 2 =
        A.natDegree * v + B.natDegree * v := by
    rw [← Nat.mul_add, ← Nat.add_mul, hval, hdeg]
  have hExact : A.natDegree * v = D * (A.coeff 0).natAbs.factorization 2 := by omega
  have hvlt : v < p := by
    have hbound : 2 * v ≤ n := Nat.mul_factorization_le
    dsimp [n] at hbound
    omega
  have hcop : p.Coprime v :=
    hp.coprime_iff_not_dvd.2 (fun h => (not_le_of_gt hvlt) (Nat.le_of_dvd hv h))
  refine ⟨?_, hExact⟩
  apply (hcop.pow_left k).dvd_of_dvd_mul_right
  rw [hExact, show D = n * p ^ k from rfl]
  exact (dvd_mul_left (p ^ k) n).mul_right _

end Lab
