import Dominance
import Assembly
import Networks
import Consequences
import RealGrowth

namespace Chromatic
open Network

/-- The embedding and sign information needed for one functional, restricted
    to its nonzero coefficients. -/
def Supported {K ι : Type} [Field K] [Fintype ι]
    (W : Submonoid K) (coord : K →+ (ι → ℝ)) (L : (ι → ℝ) →L[ℝ] ℝ) : Prop :=
  ∃ (r : ℕ) (σ : Fin r → K →+* ℂ) (c : Fin r → ℂ) (h : K),
    (∀ y, L (coord y) = ∑ i, (c i * σ i y).re) ∧
    (∀ i, c i ≠ 0) ∧ h ∈ W ∧ (∀ i, σ i h ≠ 0) ∧
    Function.Injective (fun i => ‖σ i h‖) ∧
    (∀ i, (σ i h).im = 0 → ∃ b ∈ W, (c i * σ i b).re < 0) ∧
    (∃ i, ∃ u ∈ W, 1 < ‖σ i u‖)

/-- End point of the formal construction. For any implementation of the
    input data, the palette count vanishes exactly in the given field. -/
theorem construct {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (W : Submonoid K) (B : ℕ → Submonoid K) (mono : Monotone B)
    (cover : ∀ w ∈ W, ∃ s, w ∈ B s) (x : K) (hx : IsIntegral ℤ x) (hne : x ≠ 2)
    (hg : 1 + (x-2)⁻¹ ∈ W)
    (coord : K →+ (ι → ℝ)) (inj : Function.Injective coord)
    (basis : ∀ i : ι, ∃ w ∈ W, coord (w-1) = Pi.single i (1 : ℝ))
    (rat : ∀ y : K, ∀ i : ι, ∃ q : ℚ, coord y i = (q : ℝ))
    (support : ∀ L, L ≠ 0 → Supported W coord L)
    (available : ℕ → Counts K → Prop)
    (realize : ∀ S w, w ∈ B S → ∃ C, available S C ∧ C.diff ≠ 0 ∧ ratio C = w) :
    ∃ (S : ℕ) (l : List (Counts K)), (∀ C ∈ l, available S C ∧ C.diff ≠ 0) ∧
      (x - S - (l.length : K)) * (palette l).1 + (palette l).2 = 0 := by
  have dir : ∀ L : (ι → ℝ) →L[ℝ] ℝ, L ≠ 0 → ∃ w ∈ W, L (coord (w-1)) < 0 := by
    intro L hL
    obtain ⟨r, σ, c, h, form, hc, hh, nz, sep, sign, i, u, hu, growth⟩ := support L hL
    obtain ⟨w, hw, hneg⟩ := directional W σ c hc u h hu hh ⟨i, growth⟩ nz sep sign
    exact ⟨w, hw, by rw [form]; exact hneg⟩
  obtain ⟨S, v, hv, he⟩ := palette_identity W B mono cover x hx hne hg coord inj basis rat dir
  have lift (l : List K) (hl : ∀ w ∈ l, w ∈ B S) :
      ∃ m : List (Counts K), (∀ C ∈ m, available S C ∧ C.diff ≠ 0) ∧ m.map ratio = l := by
    induction l with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons w t ih =>
      obtain ⟨C, hC, hd, hrat⟩ := realize S w (hl w (by simp))
      obtain ⟨m, hm, heq⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
      refine ⟨C :: m, ?_, by rw [List.map_cons, heq, hrat]⟩
      intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · exact ⟨hC, hd⟩
      · exact hm D hD
  obtain ⟨l, hl, rfl⟩ := lift v hv
  refine ⟨S, l, hl, palette_zero x S l (fun C hC => (hl C hC).2) ?_⟩
  simpa using he

#print axioms construct
end Chromatic
