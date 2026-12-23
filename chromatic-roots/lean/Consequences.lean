import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.SeparableDegree

/- The graph predicate includes the usual monicity condition.
   The two unformalized directions are explicit theorem parameters. -/
namespace Chromatic
open Polynomial ComplexConjugate

def Root (z : ℂ) : Prop :=
  ∃ (v : ℕ) (G : SimpleGraph (Fin v)) (P : ℤ[X]), P.Monic ∧
    (∀ q : ℕ, P.eval (q : ℤ) = (Nat.card (G.Coloring (Fin q)) : ℤ)) ∧ aeval z P = 0

def Allowed (z : ℂ) : Prop :=
  z.im = 0 → z.re = 0 ∨ z.re = 1 ∨ 32 / 27 < z.re

def RealGap : Prop := ∀ z : ℂ, Root z → Allowed z

def SufficesForRoot : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (x : K) (ι : K →ₐ[ℚ] ℂ), IsIntegral ℤ x →
    (∀ σ : K →ₐ[ℚ] ℂ, Allowed (σ x)) → Root (ι x)

lemma integral {z : ℂ} (h : Root z) : IsIntegral ℤ z := by
  obtain ⟨_, _, P, hm, _, hz⟩ := h
  exact ⟨P, hm, hz⟩

lemma transfer {K : Type} [Field K] [Algebra ℚ K] (ι σ : K →ₐ[ℚ] ℂ)
    {x : K} (h : Root (ι x)) : Root (σ x) := by
  obtain ⟨v, G, P, hm, hc, hz⟩ := h
  refine ⟨v, G, P, hm, hc, ?_⟩
  have hx : aeval x P = 0 := by
    apply ι.injective
    rw [map_zero]
    exact (aeval_algHom_apply (ι.restrictScalars ℤ) x P).symm.trans hz
  exact (aeval_algHom_apply (σ.restrictScalars ℤ) x P).trans (by rw [hx, map_zero])

lemma represent {z : ℂ} (hz : IsIntegral ℤ z) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K)
      (x : K) (ι : K →ₐ[ℚ] ℂ), IsIntegral ℤ x ∧ ι x = z := by
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let x : K := IntermediateField.AdjoinSimple.gen ℚ z
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hz.tower_top
  refine ⟨K, inferInstance, inferInstance, inferInstance, x, K.val, ?_, rfl⟩
  exact (isIntegral_algebraMap_iff (B := ℂ)).mp (show IsIntegral ℤ (algebraMap K ℂ x) from hz)

theorem translation (make : SufficesForRoot) (z : ℂ) (hz : IsIntegral ℤ z) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Root (z + n) := by
  obtain ⟨K, f, a, d, x, ι, hx, rfl⟩ := represent hz
  obtain ⟨b, hb⟩ := Finite.bddAbove_range (fun σ : K →ₐ[ℚ] ℂ => 32 / 27 - (σ x).re)
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine ⟨N, fun n hn => ?_⟩
  rw [← map_natCast ι n, ← map_add]
  apply make K _ ι (hx.add (isIntegral_natCast n))
  intro σ _
  right; right
  simp only [map_add, map_natCast, Complex.add_re, Complex.natCast_re]
  have hs : 32 / 27 - (σ x).re ≤ b := hb ⟨σ, rfl⟩
  have h : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma allowed_mul {z : ℂ} (hz : Allowed z) (n : ℕ) : Allowed (n * z) := by
  intro h
  simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero] at h
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  rcases mul_eq_zero.mp h with hn | hi
  · left; rw [hn, zero_mul]
  rcases hz hi with h0 | h1 | h2
  · left; rw [h0, mul_zero]
  · rw [h1, mul_one]
    rcases n with _ | _ | n
    · simp
    · simp
    · right; right
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
  · by_cases hn : n = 0
    · simp [hn]
    right; right
    have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    nlinarith

theorem multiplication (make : SufficesForRoot) (gap : RealGap) (z : ℂ) (hz : Root z)
    (n : ℕ) : Root (n * z) := by
  obtain ⟨K, f, a, d, x, ι, hx, rfl⟩ := represent (integral hz)
  rw [← map_natCast ι n, ← map_mul]
  apply make K _ ι ((isIntegral_natCast n).mul hx)
  intro σ
  rw [map_mul, map_natCast]
  exact allowed_mul (gap _ (transfer ι σ hz)) n

/-- The only possible exceptional prime for a nonreal value is the order of z / conj z. -/
lemma real_of_prime_power_real (z : ℂ) (p : ℕ) (hp : p.Prime)
    (hne : orderOf (z / conj z) ≠ p) (h : (z ^ p).im = 0) : z.im = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  have hc : conj z ≠ 0 := by simpa using hz
  have hd : orderOf (z / conj z) ∣ p := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [div_pow, ← map_pow, Complex.conj_eq_iff_im.mpr h, div_self (pow_ne_zero _ hz)]
  have he := orderOf_eq_one_iff.mp ((Nat.dvd_prime hp).mp hd |>.resolve_right hne)
  exact Complex.conj_eq_iff_im.mp ((div_eq_one_iff_eq hc).mp he).symm

lemma allowed_pow {z : ℂ} (hz : Allowed z) {p : ℕ} (hp : p.Prime)
    (hne : orderOf (z / conj z) ≠ p) : Allowed (z ^ p) := by
  intro hi
  have hr := real_of_prime_power_real z p hp hne hi
  have he : (z ^ p).re = z.re ^ p := by
    obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.mp (Complex.conj_eq_iff_im.mpr hr)
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]
  rw [he]
  rcases hz hr with h | h | h
  · left; rw [h, zero_pow hp.ne_zero]
  · right; left; rw [h, one_pow]
  · right; right
    exact h.trans_le (by simpa using pow_le_pow_right₀ (a := z.re) (by linarith) hp.one_lt.le)

theorem large_prime_exponents (make : SufficesForRoot) (gap : RealGap) (z : ℂ) (hz : Root z) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → Root (z ^ p) := by
  obtain ⟨K, f, a, d, x, ι, hx, rfl⟩ := represent (integral hz)
  obtain ⟨b, hb⟩ := Finite.bddAbove_range (fun σ : K →ₐ[ℚ] ℂ => orderOf (σ x / conj (σ x)))
  refine ⟨b + 1, fun p h hp => ?_⟩
  rw [← map_pow]
  apply make K _ ι (hx.pow p)
  intro σ
  rw [map_pow]
  apply allowed_pow (gap _ (transfer ι σ hz)) hp
  exact ne_of_lt (lt_of_le_of_lt (hb ⟨σ, rfl⟩) h)

theorem powers (make : SufficesForRoot) (gap : RealGap) (z : ℂ) (hz : Root z) :
    ∃ n : ℕ, 1 < n ∧ Root (z ^ n) := by
  obtain ⟨N, hN⟩ := large_prime_exponents make gap z hz
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes N
  exact ⟨p, hp.one_lt, hN p h hp⟩

#print axioms translation
#print axioms multiplication
#print axioms powers
end Chromatic
