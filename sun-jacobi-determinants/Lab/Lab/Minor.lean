module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Invertibility of a principal minor via its complement -/

@[expose] public section
namespace Lab

open Matrix

theorem minor_unit {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {R : Type} [CommRing R]
    (A B : Matrix I I R) (h : A * B = 1) (e : J → I) (d : K → I)
    (he : Function.Injective e) (hd : Function.Injective d)
    (hc : ∀ i, (∃ j, e j = i) ↔ ¬ ∃ k, d k = i)
    (hu : IsUnit (B.submatrix d d).det) : IsUnit (A.submatrix e e).det := by
  classical
  let indices : J ⊕ K ≃ I := Equiv.ofBijective (Sum.elim e d) (by
    constructor
    · intro x y hxy
      rcases x with j | k <;> rcases y with j' | k'
      · exact congrArg Sum.inl (he hxy)
      · exact False.elim ((hc (e j)).mp ⟨j, rfl⟩ ⟨k', hxy.symm⟩)
      · exact False.elim ((hc (e j')).mp ⟨j', rfl⟩ ⟨k, hxy⟩)
      · exact congrArg Sum.inr (hd hxy)
    · intro i
      by_cases hi : ∃ k, d k = i
      · obtain ⟨k, hk⟩ := hi
        exact ⟨Sum.inr k, hk⟩
      · obtain ⟨j, hj⟩ := (hc i).mpr hi
        exact ⟨Sum.inl j, hj⟩)
  let A' := A.submatrix indices indices
  let B' := B.submatrix indices indices
  have h' : A' * B' = 1 := by
    dsimp only [A', B']
    rw [submatrix_mul_equiv, h, submatrix_one_equiv]
  have hdetA : IsUnit A'.det :=
    isUnit_iff_exists_inv.mpr ⟨B'.det, by rw [← det_mul, h', det_one]⟩
  have blocks := h'
  rw [← fromBlocks_toBlocks A', ← fromBlocks_toBlocks B', fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj] at blocks
  obtain ⟨_, h₁₂, _, h₂₂⟩ := blocks
  -- Keep the right block column of B' and use the identity for the left column.
  let T := fromBlocks (1 : Matrix J J R) B'.toBlocks₁₂ 0 B'.toBlocks₂₂
  have hT : A' * T = fromBlocks A'.toBlocks₁₁ 0 A'.toBlocks₂₁ 1 := by
    dsimp only [T]
    conv_lhs => rw [← fromBlocks_toBlocks A']
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, h₁₂, h₂₂]
  have hdetT : IsUnit T.det := by
    dsimp only [T]
    rw [det_fromBlocks_zero₂₁, det_one, one_mul]
    exact hu
  have hdet := hdetA.mul hdetT
  rw [← det_mul, hT, det_fromBlocks_zero₁₂, det_one, mul_one] at hdet
  exact hdet

end Lab
