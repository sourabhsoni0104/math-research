import Cone
import Multiplicities

namespace Chromatic
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

lemma as_list {W : Submonoid K} {v : K} (hv : v ∈ sums W) :
    ∃ l : List K, (∀ w ∈ l, w ∈ W) ∧ l.sum - (l.length : K) = v := by
  induction hv using AddSubmonoid.closure_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨[w], by simp [hw], by simp⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨l, hl, rfl⟩ := ix
    obtain ⟨m, hm, rfl⟩ := iy
    refine ⟨l ++ m, ?_, ?_⟩
    · intro w hw
      exact (List.mem_append.mp hw).elim (hl w) (hm w)
    · rw [List.sum_append, List.length_append, Nat.cast_add]
      ring

/-- From the directional condition to an exact finite palette identity.
    The map c gives rational coordinates in a basis of available differences. -/
theorem palette_identity (W : Submonoid K) (B : ℕ → Submonoid K) (mono : Monotone B)
    (cover : ∀ w ∈ W, ∃ s, w ∈ B s) (x : K) (hx : IsIntegral ℤ x) (hne : x ≠ 2)
    (hg : 1 + (x-2)⁻¹ ∈ W)
    (c : K →+ (ι → ℝ)) (inj : Function.Injective c)
    (basis : ∀ i : ι, ∃ w ∈ W, c (w-1) = Pi.single i (1 : ℝ))
    (rat : ∀ y : K, ∀ i : ι, ∃ q : ℚ, c y i = (q : ℝ))
    (dir : ∀ L : (ι → ℝ) →L[ℝ] ℝ, L ≠ 0 → ∃ w ∈ W, L (c (w-1)) < 0) :
    ∃ (S : ℕ) (l : List K), (∀ w ∈ l, w ∈ B S) ∧ x - S - (l.length : K) + l.sum = 0 := by
  let M := (sums W).map c
  have hm : Directions M := by
    intro L hL
    obtain ⟨w, hw, hv⟩ := dir L hL
    exact ⟨_, ⟨_, diffs_mem hw, rfl⟩, hv⟩
  have hb (i : ι) : Pi.single i (1 : ℝ) ∈ M := by
    obtain ⟨w, hw, hv⟩ := basis i
    exact ⟨_, diffs_mem hw, hv⟩
  have hr : ∀ v ∈ M, ∀ i, ∃ q : ℚ, v i = (q : ℝ) := by
    rintro _ ⟨y, _, rfl⟩
    exact rat y
  have h : ∀ v ∈ diffs W, ∃ k : ℕ, (k+1) • (-v) ∈ sums W := by
    intro v hv
    have hv' : c v ∈ M := ⟨v, AddSubmonoid.subset_closure hv, rfl⟩
    obtain ⟨n, hn, y, hy, he⟩ := cone M hm hb hr (c v) hv'
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ hn)
    | succ k =>
      have he' : y = (k+1) • (-v) := inj (by rw [map_nsmul, map_neg]; exact he)
      exact ⟨k, he' ▸ hy⟩
  obtain ⟨S, hS⟩ := budget W B mono cover x hx hne hg h
  obtain ⟨l, hl, he⟩ := as_list hS
  refine ⟨S, l, hl, ?_⟩
  rw [show x - S - (l.length : K) + l.sum = (l.sum - (l.length : K)) - (S-x) by ring, he]
  exact sub_self _

#print axioms palette_identity
end Chromatic
