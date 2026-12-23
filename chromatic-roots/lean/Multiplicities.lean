import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Polynomial Finset
namespace Chromatic
variable {K : Type} [Field K]

/-- Words with a fixed upper bound on shifts form a multiplicative monoid. -/
def diffs (W : Submonoid K) : Set K := {v | ∃ w ∈ W, w - 1 = v}
def sums (W : Submonoid K) := AddSubmonoid.closure (diffs W)

lemma diffs_mem {W : Submonoid K} {w : K} (hw : w ∈ W) : w-1 ∈ sums W :=
  AddSubmonoid.subset_closure ⟨w, hw, rfl⟩

lemma undo {W : Submonoid K}
    (h : ∀ v ∈ diffs W, ∃ k : ℕ, (k+1) • (-v) ∈ sums W) :
    ∀ v ∈ AddSubgroup.closure (diffs W), v ∈ sums W := by
  have inv (v : K) (hv : v ∈ diffs W) : -v ∈ sums W := by
    obtain ⟨k, hk⟩ := h v hv
    have hv' : v ∈ sums W := AddSubmonoid.subset_closure hv
    have H := (sums W).add_mem hk ((sums W).nsmul_mem hv' k)
    rwa [add_smul, one_smul, smul_neg, add_right_comm, neg_add_cancel, zero_add] at H
  intro v hv
  suffices v ∈ sums W ∧ -v ∈ sums W from this.1
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨AddSubmonoid.subset_closure hx, inv x hx⟩
  | zero => simp
  | add x y _ _ ix iy =>
    exact ⟨(sums W).add_mem ix.1 iy.1, by rw [neg_add]; exact (sums W).add_mem ix.2 iy.2⟩
  | neg x _ ix => exact ⟨ix.2, by simpa using ix.1⟩

/-- If an additive subgroup is stable under division by a nonzero algebraic
    integer a, it is also stable under multiplication by a. -/
lemma cancel_inverse (H : AddSubgroup K) (a : K) (ha : a ≠ 0) (hint : IsIntegral ℤ a)
    (stable : ∀ y ∈ H, y * a⁻¹ ∈ H) (t : K) (ht : t * a⁻¹ ∈ H) : t ∈ H := by
  have powmem (n : ℕ) : t * (a⁻¹)^(n+1) ∈ H := by
    induction n with
    | zero => simpa using ht
    | succ n ih => rw [pow_succ _ (n+1), ← mul_assoc]; exact stable _ ih
  obtain ⟨p, hm, he⟩ := hint
  change aeval a p = 0 at he
  rw [aeval_eq_sum_range, sum_range_succ, hm.coeff_natDegree, one_smul] at he
  let d := p.natDegree
  have heq : (∑ i ∈ range d, p.coeff i • a^i) = -(a^d) := eq_neg_of_add_eq_zero_left he
  have hs : (∑ i ∈ range d, p.coeff i • a^i) * (t*(a⁻¹)^d) ∈ H := by
    rw [Finset.sum_mul]
    apply H.sum_mem
    intro i hi
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (mem_range.mp hi)
    have hpow : a^i * (t*(a⁻¹)^d) = t*(a⁻¹)^(n+1) := by
      rw [show d = i+(n+1) by omega, pow_add]
      rw [inv_pow a i]; field_simp
    rw [smul_mul_assoc, hpow]
    exact H.zsmul_mem (powmem n) _
  rw [heq, neg_mul, show a^d * (t*(a⁻¹)^d) = t by rw [inv_pow]; field_simp] at hs
  exact H.neg_mem_iff.mp hs

lemma integral_targets (W : Submonoid K) (x : K) (hx : IsIntegral ℤ x) (hne : x ≠ 2)
    (hg : 1 + (x-2)⁻¹ ∈ W)
    (h : ∀ v ∈ diffs W, ∃ k : ℕ, (k+1) • (-v) ∈ sums W) :
    (1 : K) ∈ sums W ∧ -x ∈ sums W := by
  let H := AddSubgroup.closure (diffs W)
  let a := x-2
  let g := 1 + a⁻¹
  have gen {w : K} (hw : w ∈ W) : w-1 ∈ H :=
    AddSubgroup.subset_closure ⟨w, hw, rfl⟩
  have stable : ∀ y ∈ H, y * a⁻¹ ∈ H := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      rw [show (w-1)*a⁻¹ = ((w*g-1) - (w-1)) - (g-1) by dsimp [g]; ring]
      exact H.sub_mem (H.sub_mem (gen (W.mul_mem hw hg)) (gen hw)) (gen hg)
    | zero => simp
    | add u v _ _ iu iv => rw [add_mul]; exact H.add_mem iu iv
    | neg u _ iu => rw [neg_mul]; exact H.neg_mem iu
  have ha : a ≠ 0 := sub_ne_zero.mpr hne
  have hi : IsIntegral ℤ a := hx.sub (by simpa using (isIntegral_natCast (R := ℤ) (B := K) 2))
  have step := cancel_inverse H a ha hi stable
  have h1 : (1 : K) ∈ H := step 1 (by simpa [a] using gen hg)
  have h2 : a ∈ H := step a (by rwa [mul_inv_cancel₀ ha])
  have h3 : x ∈ H := by
    rw [show x = a + (1+1) by dsimp [a]; ring]
    exact H.add_mem h2 (H.add_mem h1 h1)
  exact ⟨undo h _ h1, undo h _ (H.neg_mem h3)⟩

lemma sums_mono {U V : Submonoid K} (h : U ≤ V) : sums U ≤ sums V := by
  apply AddSubmonoid.closure_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  exact diffs_mem (h hw)

/-- Fix a common shift budget only after obtaining the two finite sums.
    The same budget can then be used to represent S - x. -/
theorem budget (W : Submonoid K) (B : ℕ → Submonoid K) (mono : Monotone B)
    (cover : ∀ w ∈ W, ∃ s, w ∈ B s) (x : K) (hx : IsIntegral ℤ x) (hne : x ≠ 2)
    (hg : 1 + (x-2)⁻¹ ∈ W)
    (h : ∀ v ∈ diffs W, ∃ k : ℕ, (k+1) • (-v) ∈ sums W) :
    ∃ S : ℕ, (S : K) - x ∈ sums (B S) := by
  have lift (y : K) (hy : y ∈ sums W) : ∃ s, y ∈ sums (B s) := by
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      obtain ⟨s, hs⟩ := cover w hw
      exact ⟨s, diffs_mem hs⟩
    | zero => exact ⟨0, (sums _).zero_mem⟩
    | add u v _ _ iu iv =>
      obtain ⟨s, hs⟩ := iu
      obtain ⟨t, ht⟩ := iv
      exact ⟨max s t, (sums _).add_mem (sums_mono (mono (le_max_left s t)) hs)
        (sums_mono (mono (le_max_right s t)) ht)⟩
  obtain ⟨h1, h2⟩ := integral_targets W x hx hne hg h
  obtain ⟨s, hs⟩ := lift _ h1
  obtain ⟨t, ht⟩ := lift _ h2
  let S := max s t
  have hS := (sums (B S)).nsmul_mem (sums_mono (mono (le_max_left s t)) hs) S
  rw [nsmul_eq_mul, mul_one] at hS
  refine ⟨S, ?_⟩
  rw [sub_eq_add_neg]
  exact (sums _).add_mem hS (sums_mono (mono (le_max_right s t)) ht)

#print axioms budget
end Chromatic
