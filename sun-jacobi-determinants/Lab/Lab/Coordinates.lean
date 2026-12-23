module
public import Lab.Certificate
public import Lab.Statement
public import Mathlib.Tactic.Ring

/-! # Local coordinates for the Jacobi-symbol matrix -/

@[expose] public section
namespace Lab
noncomputable section

abbrev F := ZMod 1823
set_option maxRecDepth 8000 in
instance primeP : Fact (Nat.Prime 1823) := ⟨by decide +kernel⟩

def power5 (i : G) : F := 5 ^ i.val

private lemma pow_ne (i : G) : power5 i ≠ 0 :=
  pow_ne_zero _ (by decide : (5 : F) ≠ 0)

private theorem pow_add_index (i j : G) : power5 (i+j) = power5 i * power5 j := by
  unfold power5
  rw [ZMod.val_add, ← pow_add]
  have hm := Nat.mod_add_div (i.val + j.val) 1822
  calc
    _ = (5 : F) ^ ((i.val + j.val) % 1822 + 1822 * ((i.val+j.val) / 1822)) := by
      rw [pow_add, pow_mul, show (5 : F) ^ 1822 = 1 by decide +kernel, one_pow, mul_one]
    _ = _ := by rw [hm]

set_option maxRecDepth 10000 in
private theorem noShort :
    allN (fun j => decide (5 ^ (j+1) % 1823 ≠ 1)) 1821 = true := by
  decide +kernel

private theorem pow_inj : Function.Injective power5 := by
  intro i j hij
  have hh : power5 (i-j) = 1 := by
    apply mul_right_cancel₀ (pow_ne j)
    rw [← pow_add_index, sub_add_cancel, hij, one_mul]
  by_contra h
  have hz := (ZMod.val_eq_zero (i-j)).not.mpr (sub_ne_zero.mpr h)
  have hl := (i-j).val_lt
  have hn := of_decide_eq_true (of_allN noShort ((i-j).val-1) (by omega))
  rw [Nat.sub_add_cancel (by omega)] at hn
  apply hn
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat]
  change (power5 (i-j)).val = 1
  rw [hh]
  rfl

def coord : P → F
  | none => 0
  | some j => power5 j

def logEquiv : P ≃ F := Equiv.ofBijective coord (by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [P, F, G, ZMod.card]⟩
  rintro (_ | x) (_ | y) he
  · rfl
  · exact (pow_ne y he.symm).elim
  · exact (pow_ne x he).elim
  · exact congrArg some (pow_inj he))

/-- Euler's criterion shifted by 1 to have representatives 0,1,2. -/
theorem symbol_value (p : ℕ) [Fact p.Prime] (hp : 2 < p) (z : ℤ) :
    (jacobiSym z p : R) = (((((z : ZMod p) ^ (p/2) + 1).val) : ℕ) : R) - 1 := by
  rw [← legendreSym.eq_pow, jacobiSym.legendreSym.to_jacobiSym]
  rcases jacobiSym.trichotomy z p with hz | hz | hz
  · rw [hz, Int.cast_zero, Int.cast_zero, zero_add, ZMod.val_one, Nat.cast_one, sub_self]
  · have ht : ((1 : ZMod p) + 1).val = 2 := by
      rw [one_add_one_eq_two, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by simp]
      exact ZMod.val_natCast_of_lt hp
    rw [hz, Int.cast_one, Int.cast_one, ht, Nat.cast_ofNat]
    ring
  · simp [hz]

private lemma killed (j : G) : (power5 j ^ 2) ^ 911 = 1 := by
  rw [← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one (pow_ne j)

private lemma match_f (i : G) :
    (((power5 i ^ 2 + 5 * power5 i + 5) ^ 911 + 1).val : R) = f i := by
  unfold f fv
  apply congrArg (Nat.cast : ℕ → R)
  rw [← ZMod.val_natCast]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    ZMod.natCast_mod, power5]

theorem local_value (x y : ℤ) (i j : P)
    (hi : (x : F) = coord i) (hj : (y : F) = coord j) :
    (jacobiSym (x ^ 2 + 5*x*y + 5*y ^ 2) 1823 : R) = localMat f i j := by
  rw [symbol_value _ (by decide)]
  push_cast
  rw [hi, hj]
  change (((((coord i)^2+5*coord i*coord j+5*(coord j)^2)^911+1).val : R) - 1) = _
  rcases i with _ | i <;> rcases j with _ | j
  · decide +kernel
  · change _ = (-1 : R)
    simp only [coord, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add,
      mul_pow, killed, mul_one]
    decide +kernel
  · change _ = (1 : R)
    simp only [coord, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, killed]
    decide +kernel
  · have he : power5 i ^ 2 + 5 * power5 i * power5 j + 5 * power5 j ^ 2 =
        (power5 (i-j) ^ 2 + 5 * power5 (i-j) + 5) * power5 j ^ 2 := by
      have hx : power5 i = power5 (i-j) * power5 j := by rw [← pow_add_index, sub_add_cancel]
      rw [hx]
      ring
    simp only [coord, he, mul_pow, killed, mul_one, match_f]
    rfl

end
end Lab
