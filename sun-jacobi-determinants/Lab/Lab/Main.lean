module
public import Lab.Reduction

/-! # A counterexample to Sun's Conjecture 5.6(ii) -/
@[expose] public section
namespace Lab

private lemma entry (x y : ℕ) :
    let a := (x : ℤ)
    let b := (y : ℤ)
    (jacobiSym (a ^ 2 + 5 * a * b + 5 * b ^ 2) 5469 : R) = full (pos x) (pos y) := by
  intro a b
  have hm (z : ℤ) : jacobiSym z 5469 = jacobiSym z 3 * jacobiSym z 1823 :=
    jacobiSym.mul_right z 3 1823
  rw [hm, Int.cast_mul]
  have hl (j : ℕ) : ((j : ℤ) : F) = coord (logEquiv.symm (j : F)) := by
    rw [Int.cast_natCast]
    exact (logEquiv.apply_symm_apply _).symm
  rw [local_value a b _ _ (hl x) (hl y), symbol_value 3 (by decide)]
  dsimp only [a, b]
  push_cast
  rfl

theorem det_unit : IsUnit ((truncated 5469).det : R) := by
  let φ := Int.castRingHom R
  have h : φ.mapMatrix (truncated 5469) = full.submatrix idx idx := by
    ext i j
    have he := entry (i.val+2) (j.val+2)
    simp only [Nat.cast_add, Nat.cast_ofNat] at he
    exact he
  change IsUnit (φ (truncated 5469).det)
  rw [RingHom.map_det, h]
  exact reduced_unit

private theorem nonzero_jacobi (a : ℤ) (h : IsUnit (a : R)) : jacobiSym a 5469 ≠ 0 := by
  apply jacobiSym.ne_zero
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  apply (ZMod.isUnit_iff_coprime _ 5469).mp
  cases a with
  | ofNat n => simpa using h
  | negSucc n => simpa [add_comm] using h.neg

theorem counterexample : jacobiSym (truncated 5469).det 5469 ≠ 0 :=
  nonzero_jacobi _ det_unit

theorem main_theorem : ¬ Conjecture := by
  intro H
  exact counterexample (H 5469 (by decide) (by exact ⟨2734, rfl⟩)
    (Or.inr (Or.inr ⟨by decide, by decide⟩)))

end Lab
