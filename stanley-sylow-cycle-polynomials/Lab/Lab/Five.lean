module
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Lab.Recurrence
public import Lab.Degree

/-! # The two Sophie Germain factors in the companion question of Jandhyala, section 7 -/
public section
namespace Lab
open Polynomial

/-- When u is either sign of 5^((5^k-1)/4), these are Stanley's two factors. -/
noncomputable def sophie (k : ℕ) (u : ℤ) : ℤ[X] :=
  cycles 5 k ^ 2 + C (2 * u) * cycles 5 k + C (2 * u ^ 2)

private theorem sophie_props (k : ℕ) (u : ℤ) :
    (sophie k u).Monic ∧ (sophie k u).natDegree = 2 * 5 ^ k := by
  obtain ⟨hm, hd, _⟩ := cycle_props (show Nat.Prime 5 by decide) k
  have hp : 0 < 5 ^ k := by positivity
  have hl : (C (2 * u) * cycles 5 k).natDegree < (cycles 5 k ^ 2).natDegree := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_C, natDegree_pow, hd]
    omega
  have he := natDegree_add_eq_left_of_natDegree_lt hl
  unfold sophie
  refine ⟨((hm.pow 2).add_of_left (degree_lt_degree hl)).add_of_left (degree_lt_degree ?_), ?_⟩
  · rw [natDegree_C, he, natDegree_pow, hd]
    omega
  · rw [natDegree_add_C, he, natDegree_pow, hd]

private theorem half_irred {k : ℕ} {A B : ℤ[X]} (ha : A.Monic) (hb : B.Monic)
    (hd : A.natDegree = 2 * 5 ^ k) (hab : A * B = layer 5 k) :
    Irreducible (A.map (algebraMap ℤ ℚ)) := by
  have hp : 0 < 5 ^ k := by positivity
  rw [← ha.irreducible_iff_irreducible_map_fraction_map, ha.irreducible_iff_natDegree]
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, natDegree_one] at hd
    omega
  intro P Q hP hQ hPQ
  obtain ⟨_, _, H, hH, ho⟩ := layer_props (show Nat.Prime 5 by decide) (by decide) k
  have hh := (degree_constraints (show Nat.Prime 5 by decide) (by decide) hP (hQ.mul hb)
    (by rw [← mul_assoc, hPQ, hab, hH]) ho).2
  have hv₂ : (5 - 1 : ℕ).factorization 2 = 2 := by
    change (2 ^ 2 : ℕ).factorization 2 = 2
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  rw [hv₂, show (5 - 1 : ℕ) = 4 by rfl] at hh
  have hv : 2 * 5 ^ k ∣ P.natDegree := by
    refine ⟨(P.coeff 0).natAbs.factorization 2, ?_⟩
    apply Nat.mul_right_cancel (show 0 < 2 by decide)
    rw [hh]
    ring
  rw [← hPQ, hP.natDegree_mul hQ] at hd
  by_cases hz : P.natDegree = 0
  · exact Or.inl hz
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hv
  right
  omega

theorem five (k : ℕ) :
    let u := (5 : ℤ) ^ ((5 ^ k - 1 : ℕ) / 4)
    sophie k u * sophie k (-u) = layer 5 k ∧
    Irreducible ((sophie k u).map (algebraMap ℤ ℚ)) ∧
    Irreducible ((sophie k (-u)).map (algebraMap ℤ ℚ)) := by
  intro u
  obtain ⟨ha, da⟩ := sophie_props k u
  obtain ⟨hb, db⟩ := sophie_props k (-u)
  have h : 4 ∣ 5 ^ k - 1 := by
    apply (Nat.modEq_iff_dvd' (one_le_pow₀ (show 1 ≤ 5 by decide))).mp
    simpa only [one_pow] using (show 1 ≡ 5 [MOD 4] by decide).pow k
  have he : (5 : ℤ) ^ (5 ^ k - 1) = u ^ 4 := by
    dsimp only [u]
    rw [← pow_mul, Nat.div_mul_cancel h]
  have hab : sophie k u * sophie k (-u) = layer 5 k := by
    rw [layer, Nat.cast_ofNat, he]
    norm_num only [sophie, Nat.reduceSub, Nat.cast_ofNat, map_mul, map_neg, map_pow, map_ofNat]
    ring
  exact ⟨hab, half_irred ha hb da hab, half_irred hb ha db ((mul_comm _ _).trans hab)⟩

end Lab
