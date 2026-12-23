import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Set Filter Topology
namespace Chromatic
variable {ι : Type}
local notation "V" => (ι → ℝ)

/-- Saturating an additive monoid by positive natural denominators. -/
def sat (M : AddSubmonoid V) : AddSubmonoid V where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ M}
  zero_mem' := ⟨1, by decide, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, mul_smul, Nat.mul_comm, mul_smul]
    exact M.add_mem (M.nsmul_mem hx m) (M.nsmul_mem hy n)

lemma to_sat {M : AddSubmonoid V} {x : V} (h : x ∈ M) : x ∈ sat M :=
  ⟨1, by decide, by simpa using h⟩

lemma sat_rat {M : AddSubmonoid V} {x : V} (h : x ∈ sat M) {q : ℚ} (hq : 0 ≤ q) :
    (q : ℝ) • x ∈ sat M := by
  obtain ⟨n, hn, hx⟩ := h
  refine ⟨n*q.den, Nat.mul_pos hn q.den_pos, ?_⟩
  have he : (q.den : ℝ) * q = (q.num.toNat : ℝ) := by
    have hh : (q.den : ℚ) * q = (q.num.toNat : ℚ) := by
      rw [Rat.den_mul_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
    exact_mod_cast hh
  rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ q.den, smul_smul, he,
    Nat.cast_smul_eq_nsmul, smul_comm]
  exact M.nsmul_mem hx _

lemma sat_convex (M : AddSubmonoid V) : Convex ℝ (closure (sat M : Set V)) := by
  have H (x : V) (hx : x ∈ sat M) (a : ℝ) (ha : 0 ≤ a) :
      a • x ∈ closure (sat M : Set V) := by
    rw [← abs_of_nonneg ha]
    refine Rat.denseRange_cast.induction_on (p := fun t : ℝ =>
      |t| • x ∈ closure (sat M : Set V)) a ?_ ?_
    · exact isClosed_closure.preimage (continuous_id.abs.smul continuous_const)
    · intro q
      rw [← Rat.cast_abs]
      exact subset_closure (sat_rat hx (abs_nonneg q))
  have step (a : ℝ) (ha : 0 ≤ a) :
      closure (sat M : Set V) ⊆ {x : V | a • x ∈ closure (sat M : Set V)} := by
    apply closure_minimal (fun x hx => H x hx a ha)
    exact isClosed_closure.preimage (show Continuous (fun x : V => a • x) by fun_prop)
  intro x hx y hy a b ha hb _
  exact (sat M).topologicalClosure.add_mem (step a ha hx) (step b hb hy)

variable [Fintype ι]
def Directions (M : AddSubmonoid V) : Prop :=
  ∀ L : V →L[ℝ] ℝ, L ≠ 0 → ∃ v ∈ M, L v < 0

lemma sat_dense {M : AddSubmonoid V} (h : Directions M) (x : V) :
    x ∈ closure (sat M : Set V) := by
  by_contra hx
  obtain ⟨L, u, h1, h2⟩ := geometric_hahn_banach_point_closed (sat_convex M) isClosed_closure hx
  have hu := h2 0 (subset_closure (sat M).zero_mem)
  rw [map_zero] at hu
  have hL : L ≠ 0 := by intro he; rw [he] at h1; simp at h1; linarith
  obtain ⟨v, hv, hv'⟩ := h L hL
  obtain ⟨n, hn⟩ := exists_nat_gt (u / L v)
  have hf := h2 _ (subset_closure (to_sat (M.nsmul_mem hv n)))
  rw [map_nsmul, nsmul_eq_mul] at hf
  exact (not_lt.mpr hf.le) ((div_lt_iff_of_neg hv').mp hn)

variable [DecidableEq ι]

/-- A rational-coordinate monoid containing the unit vectors and meeting the
    negative side of every nonzero linear functional has all additive inverses
    after saturation. Strict inequalities avoid a boundary approximation. -/
theorem cone (M : AddSubmonoid V) (h : Directions M)
    (basis : ∀ i : ι, Pi.single i (1 : ℝ) ∈ M)
    (rat : ∀ v ∈ M, ∀ i, ∃ q : ℚ, v i = (q : ℝ))
    (v : V) (hv : v ∈ M) : -v ∈ sat M := by
  let U := ⋂ i : ι, {y : V | y i < -v i}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i) continuous_const
  have ht : (fun i => -v i - 1) ∈ U := mem_iInter.mpr fun i => sub_lt_self (-v i) zero_lt_one
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp (sat_dense h _) U ho ht
  have hq (i : ι) : ∃ q : ℚ, 0 ≤ q ∧ (-v-y) i = (q : ℝ) := by
    obtain ⟨n, hn, hm⟩ := hy'
    obtain ⟨r, hr⟩ := rat v hv i
    obtain ⟨s, hs⟩ := rat _ hm i
    rw [Pi.smul_apply, nsmul_eq_mul] at hs
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have he : (-v-y) i = ((-r-s/n : ℚ) : ℝ) := by
      push_cast
      rw [Pi.sub_apply, Pi.neg_apply, hr, ← hs, mul_div_cancel_left₀ _ hn']
    refine ⟨-r-s/n, Rat.cast_nonneg (K := ℝ) |>.mp ?_, he⟩
    rw [← he]
    exact sub_nonneg.mpr (show y i < -v i from mem_iInter.mp hy i).le
  have hd : -v-y ∈ sat M := by
    have he : -v-y = ∑ i : ι, (-v-y) i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    apply (sat M).sum_mem
    intro i _
    obtain ⟨q, hq', he'⟩ := hq i
    rw [he']
    exact sat_rat (to_sat (basis i)) hq'
  simpa using (sat M).add_mem hd hy'

#print axioms cone
end Chromatic
