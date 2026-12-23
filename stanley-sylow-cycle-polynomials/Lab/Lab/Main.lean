module
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Lab.Recurrence
public import Lab.Five
public import Lab.Powers
public import Lab.Binomial

/-! # No additional factorization for Stanley's other primes -/

public section
namespace Lab
open Polynomial AdjoinRoot

private theorem predecessor_dvd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5)
    {k : ℕ} {g : ℚ[X]} (hi : Irreducible g)
    (hg : g ∣ (layer p k).map (algebraMap ℤ ℚ)) : p - 1 ∣ g.natDegree := by
  have hn : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have irr := binomial hn.ne' (hp.even_sub_one h2)
    (show (0 : ℚ) < ↑(p - 1) by exact_mod_cast hn)
    (fun _ hq hne => noOddPower hp h2 hq hne) (noFour hp h2 h5)
  have := Fact.mk hi
  let y := mk g ((cycles p k).map (algebraMap ℤ ℚ))
  have hy : y ^ (p - 1) + ↑(p - 1 : ℕ) * (p : AdjoinRoot g) ^ (p ^ k - 1) = 0 := by
    have h := mk_eq_zero.mpr hg
    rw [layer, Polynomial.map_add, Polynomial.map_pow, map_C, map_add, map_pow, mk_C,
        map_mul, map_pow, map_natCast, map_natCast, map_mul, map_pow, map_natCast, map_natCast] at h
    exact h
  have he : p - 1 ∣ p ^ k - 1 := by
    apply (Nat.modEq_iff_dvd' (one_le_pow₀ hp.one_lt.le)).mp
    simpa only [one_pow] using (Nat.modEq_sub hp.one_lt.le).symm.pow k
  obtain ⟨t, ht⟩ := he
  let z := y / (p : AdjoinRoot g) ^ t
  have hp0 : (p : AdjoinRoot g) ≠ 0 := by
    rw [← map_natCast (of g)]
    exact (map_ne_zero_iff _ (of g).injective).mpr (by exact_mod_cast hp.ne_zero)
  have hz : aeval z (X ^ (p - 1) - C (-((p - 1 : ℕ) : ℚ))) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, map_neg, map_natCast, sub_neg_eq_add]
    dsimp only [z]
    rw [div_pow, ← pow_mul, mul_comm t, ← ht]
    rw [← eq_neg_iff_add_eq_zero, div_eq_iff (pow_ne_zero _ hp0), neg_mul]
    exact eq_neg_of_add_eq_zero_left hy
  have heq := minpoly.eq_of_irreducible_of_monic irr hz (monic_X_pow_sub_C _ hn.ne')
  have hmin : IsIntegral ℚ z := ⟨_, monic_X_pow_sub_C _ hn.ne', hz⟩
  have hdiv := minpoly.degree_dvd hmin
  rw [← heq, natDegree_X_pow_sub_C, (powerBasis hi.ne_zero).finrank, powerBasis_dim] at hdiv
  exact hdiv

theorem main_theorem : Conjecture := by
  intro p hp h2 h5 k
  obtain ⟨hm, hd, H, he, ho⟩ := layer_props hp h2 k
  have hpos : 0 < ((layer p k).map (algebraMap ℤ ℚ)).natDegree := by
    rw [hm.natDegree_map, hd]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos k)
  obtain ⟨g, hgm, hi, hg⟩ := exists_monic_irreducible_factor _ (not_isUnit_of_natDegree_pos _ hpos)
  have h₁ := predecessor_dvd hp h2 h5 hi hg
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hm hg
  rw [hgm.leadingCoeff, C_1, mul_one] at hA
  have ha : A.Monic := monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)
    (hA.symm ▸ hgm)
  obtain ⟨B, hB⟩ := hm.dvd_of_fraction_map_dvd_fraction_map ha (by rw [hA]; exact hg)
  have hb := ha.of_mul_monic_left (hB ▸ hm : (A * B).Monic)
  have h₂ := (degree_constraints hp h2 ha hb (hB.symm.trans he) ho).1
  rw [← ha.natDegree_map (algebraMap ℤ ℚ), hA] at h₂
  have hcop := (Nat.coprime_self_sub_left hp.one_lt.le).mpr (Nat.coprime_one_left _)
  have hdvd := (hcop.pow_right k).mul_dvd_of_dvd_of_dvd h₁ h₂
  have heq := eq_of_monic_of_dvd_of_natDegree_le hgm (hm.map _) hg (by
    rw [hm.natDegree_map, hd]
    exact Nat.le_of_dvd hi.natDegree_pos hdvd)
  exact heq.symm ▸ hi

end Lab
