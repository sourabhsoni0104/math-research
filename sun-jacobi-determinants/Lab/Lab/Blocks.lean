module
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Circulant blocks and products of local matrices -/

@[expose] public section
namespace Lab

noncomputable section

open Matrix
open scoped BigOperators Kronecker

variable {R : Type} [CommRing R] {n : ℕ} [NeZero n]

def localMat (f : ZMod n → R) : Matrix (Option (ZMod n)) (Option (ZMod n)) R :=
  Matrix.of fun i j => match i, j with
    | none, none => 0
    | none, some _ => -1
    | some _, none => 1
    | some x, some y => f (x - y) - 1

def localInv (c : R) (h : ZMod n → R) : Matrix (Option (ZMod n)) (Option (ZMod n)) R :=
  Matrix.of fun i j => match i, j with
    | none, none => 0
    | none, some _ => c
    | some _, none => -c
    | some x, some y => h (x - y)

theorem local_mul (c : R) (f h : ZMod n → R) (hc : (n : R) * c = 1)
    (hf : ∑ i, f i = (n : R)) (hh : ∑ i, h i = 0)
    (hconv : ∀ k : ZMod n, ∑ i, f i * h (k - i) = (if k = 0 then 1 else 0) - c) :
    localMat f * localInv c h = 1 := by
  have hrow (x : ZMod n) : ∑ i : ZMod n, (f (x - i) - 1) = 0 := by
    have hsum : (∑ i : ZMod n, f (x - i)) = (n : R) :=
      ((Equiv.subLeft x).sum_comp f).trans hf
    simp [Finset.sum_sub_distrib, hsum]
  have hcol (y : ZMod n) : ∑ i : ZMod n, h (i - y) = 0 :=
    ((Equiv.subRight y).sum_comp h).trans hh
  have hxy (x y : ZMod n) :
      ∑ i : ZMod n, f (x - i) * h (i - y) = (if x = y then 1 else 0) - c := by
    calc
      ∑ i : ZMod n, f (x - i) * h (i - y) =
          ∑ i : ZMod n, f i * h ((x - y) - i) := by
        refine Fintype.sum_equiv (Equiv.subLeft x) _ _ ?_
        intro i
        simp only [Equiv.subLeft_apply, sub_sub_sub_cancel_left]
      _ = (if x = y then 1 else 0) - c := by
        simpa only [sub_eq_zero] using hconv (x - y)
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply]
  cases i with
  | none =>
    cases j with
    | none =>
      simpa [localMat, localInv, nsmul_eq_mul] using hc
    | some y =>
      simp [localMat, localInv, Finset.sum_neg_distrib, hcol y]
  | some x =>
    cases j with
    | none =>
      simp [localMat, localInv, ← Finset.sum_mul, hrow x]
    | some y =>
      simp only [localMat, localInv, Matrix.of_apply, one_mul, sub_mul, Finset.sum_sub_distrib,
        hxy x y, hcol y, sub_zero, Option.some.injEq]
      exact add_sub_cancel c _

theorem tensor_mul {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B : Matrix I I R} {C D : Matrix J J R} (h : A * B = 1) (g : C * D = 1) :
    (Matrix.of (fun i j : I × J => A i.1 j.1 * C i.2 j.2)) *
    (Matrix.of (fun i j : I × J => B i.1 j.1 * D i.2 j.2)) = (1 : Matrix (I × J) (I × J) R) := by
  change (A ⊗ₖ C) * (B ⊗ₖ D) = 1
  rw [← Matrix.mul_kronecker_mul, h, g, Matrix.one_kronecker_one]

end

end Lab
