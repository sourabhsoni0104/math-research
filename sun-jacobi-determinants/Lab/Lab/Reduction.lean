module
public import Lab.Coordinates
public import Lab.Minor
public import Mathlib.Tactic.FinCases

/-! # Restoring the three omitted indices and checking the complementary minor -/
@[expose] public section
namespace Lab
noncomputable section

abbrev I := Fin 3 × P
abbrev J := Fin (5469 - 3)

def small : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j =>
    let x : ZMod 3 := i
    let y : ZMod 3 := j
    (((x^2 + 5*x*y + 5*y^2)^1 + 1).val : R) - 1

def smallInv : Matrix (Fin 3) (Fin 3) R :=
  !![0, 2735, 2735; 2734, 1367, 4102; 2734, 4102, 1367]

theorem small_inverse : small * smallInv = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> decide +kernel

def full : Matrix I I R :=
  Matrix.of fun i j => small i.1 j.1 * localMat f i.2 j.2

def inverse : Matrix I I R :=
  Matrix.of fun i j => smallInv i.1 j.1 * localInv 1822 h i.2 j.2

theorem full_inv : full * inverse = 1 := tensor_mul small_inverse big_inverse

/-- The index of a residue in the two local matrices. -/
def pos (a : ℕ) : I := ((a : ZMod 3), logEquiv.symm (a : F))

def idx (j : J) : I := pos (j.val + 2)
def deleted : Fin 3 → I := ![(0, none), (1, some 0), (2, some 911)]

private theorem cover : Function.Surjective (fun i : Fin 5469 => pos i.val) ∧
    Function.Injective (fun i : Fin 5469 => pos i.val) := by
  suffices Function.Bijective (fun i : Fin 5469 => pos i.val) from ⟨this.2, this.1⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [I, P, G, ZMod.card]⟩
  intro i j hij
  change pos _ = pos _ at hij
  have ha : (i.val : ZMod 3) = (j.val : ZMod 3) := congrArg Prod.fst hij
  have hb : (i.val : F) = (j.val : F) := logEquiv.symm.injective (congrArg Prod.snd hij)
  let e := ZMod.chineseRemainder (show Nat.Coprime 3 1823 by decide)
  have he : (i.val : ZMod (3*1823)) = (j.val : ZMod (3*1823)) := by
    apply e.injective
    rw [map_natCast, map_natCast]
    exact Prod.ext ha hb
  have he' := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at he'
  exact Fin.ext he'

private theorem unique_pos {a b : ℕ} (ha : a < 5469) (hb : b < 5469) (he : pos a = pos b) :
    a = b :=
  congrArg Fin.val (cover.2 (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) he)

theorem idx_inj : Function.Injective idx := by
  intro i j he
  have e := unique_pos (a := i.val + 2) (b := j.val + 2) (by omega) (by omega) he
  exact Fin.ext (Nat.add_right_cancel e)

private def cut : Fin 3 → ℕ := ![0, 1, 5468]

private lemma deleted_pos (k : Fin 3) : deleted k = pos (cut k) := by
  apply Prod.ext
  · fin_cases k <;> decide +kernel
  · apply logEquiv.injective
    change coord (deleted k).2 = logEquiv (logEquiv.symm _)
    rw [Equiv.apply_symm_apply]
    fin_cases k <;> decide +kernel

theorem deleted_inj : Function.Injective deleted := by
  intro i j he
  have hx := congrArg Prod.fst he
  have hfirst : ∀ t, (deleted t).1 = t := by decide +kernel
  exact (hfirst i).symm.trans (hx.trans (hfirst j))

theorem partition_indices (i : I) :
    (∃ j, idx j = i) ↔ ¬ ∃ k, deleted k = i := by
  constructor
  · rintro ⟨j, rfl⟩ ⟨k, hk⟩
    rw [deleted_pos] at hk
    have hc : cut k = 0 ∨ cut k = 1 ∨ cut k = 5468 := by fin_cases k <;> decide +kernel
    have he := unique_pos (a := cut k) (b := j.val + 2) (by omega) (by omega) hk
    omega
  · intro h
    obtain ⟨a, ha⟩ := cover.1 i
    change pos a.val = i at ha
    have hn (k : Fin 3) : a.val ≠ cut k := by
      intro he
      exact h ⟨k, by rw [deleted_pos, ← he, ha]⟩
    have h0 : a.val ≠ 0 := hn 0
    have h1 : a.val ≠ 1 := hn 1
    have h2 : a.val ≠ 5468 := hn 2
    refine ⟨⟨a.val - 2, by omega⟩, ?_⟩
    change pos (a.val - 2 + 2) = i
    rw [Nat.sub_add_cancel (by omega), ha]

theorem complementary : IsUnit (inverse.submatrix deleted deleted).det := by
  have hd : (inverse.submatrix deleted deleted).det = (4973 : R) := by
    rw [Matrix.det_fin_three]
    decide +kernel
  rw [hd]
  exact (ZMod.isUnit_iff_coprime 4973 5469).mpr (by decide)

theorem reduced_unit : IsUnit (full.submatrix idx idx).det :=
  minor_unit full inverse full_inv idx deleted idx_inj deleted_inj partition_indices complementary

end
end Lab
