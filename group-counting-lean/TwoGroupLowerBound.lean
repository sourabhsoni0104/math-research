import DyadicGroupCount
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Intervals

namespace DyadicGroupCount.BinaryTables

open Finset

abbrev V (n : ℕ) := Fin n → ZMod 2
abbrev Slots (d r : ℕ) := (Σ j : Fin d, Fin j.val) ⊕ Fin (d - r)
abbrev Table (d r : ℕ) := Slots d r → V r

variable {d r : ℕ}

private def unitVec {n : ℕ} (i : Fin n) : V n :=
  fun j => if i = j then 1 else 0

-- The first r diagonal entries will make the central basis recoverable from squares.
private def entry (A : Table d r) (i j : Fin d) : V r :=
  if h : i.val < j.val then A (.inl ⟨j, ⟨i.val, h⟩⟩)
  else if i = j then
    if h' : i.val < r then unitVec ⟨i.val, h'⟩
    else A (.inr ⟨i.val - r, by omega⟩)
  else 0

private def B (A : Table d r) (x y : V d) : V r :=
  fun k => ∑ i, ∑ j, x i * y j * entry A i j k

private lemma B_add_l (A : Table d r) (x y z : V d) :
    B A (x+y) z = B A x z + B A y z := by
  funext k
  simp [B, add_mul, sum_add_distrib]

private lemma B_add_r (A : Table d r) (x y z : V d) :
    B A x (y+z) = B A x y + B A x z := by
  funext k
  simp [B, mul_add, add_mul, sum_add_distrib]

private lemma B_zero_l (A : Table d r) (x : V d) : B A 0 x = 0 := by
  funext k; simp [B]

private lemma B_zero_r (A : Table d r) (x : V d) : B A x 0 = 0 := by
  funext k; simp [B]

private lemma B_units (A : Table d r) (i j : Fin d) :
    B A (unitVec i) (unitVec j) = entry A i j := by
  funext k
  simp [B, unitVec, ite_mul, mul_ite]

private lemma double_zero {n : ℕ} (x : V n) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero _

@[ext] private structure Model (A : Table d r) where
  x : V d
  z : V r
  deriving Fintype

private instance (A : Table d r) : Group (Model A) where
  mul a b := ⟨a.x + b.x, a.z + b.z + B A a.x b.x⟩
  one := ⟨0, 0⟩
  inv a := ⟨a.x, a.z + B A a.x a.x⟩
  mul_assoc a b c := by
    apply Model.ext
    · exact add_assoc _ _ _
    · change (a.z + b.z + B A a.x b.x) + c.z + B A (a.x + b.x) c.x =
        a.z + (b.z + c.z + B A b.x c.x) + B A a.x (b.x + c.x)
      rw [B_add_l, B_add_r]
      abel
  one_mul a := by
    apply Model.ext
    · exact zero_add _
    · change 0 + a.z + B A 0 a.x = a.z
      simp [B_zero_l]
  mul_one a := by
    apply Model.ext
    · exact add_zero _
    · change a.z + 0 + B A a.x 0 = a.z
      simp [B_zero_r]
  inv_mul_cancel a := by
    apply Model.ext
    · exact double_zero _
    · change (a.z + B A a.x a.x) + a.z + B A a.x a.x = 0
      rw [show (a.z + B A a.x a.x) + a.z + B A a.x a.x =
        (a.z + a.z) + (B A a.x a.x + B A a.x a.x) by abel, double_zero, double_zero, zero_add]

private def central (A : Table d r) (z : V r) : Model A := ⟨0,z⟩
private def gen (A : Table d r) (i : Fin d) : Model A := ⟨unitVec i,0⟩

private lemma central_add (A : Table d r) (u v : V r) :
    central A (u+v) = central A u * central A v := by
  apply Model.ext
  · exact (zero_add _).symm
  · change u + v = u + v + B A 0 0
    rw [B_zero_l, add_zero]

private lemma square (A : Table d r) (u : Model A) :
    u ^ 2 = central A (B A u.x u.x) := by
  rw [pow_two]
  apply Model.ext
  · exact double_zero _
  · change u.z + u.z + _ = _
    rw [double_zero, zero_add]
    rfl

private lemma gen_square (A : Table d r) (i : Fin d) :
    (gen A i)^2 = central A (entry A i i) := by
  rw [square]; exact congrArg _ (B_units A i i)

private def swapWord {G : Type*} [Group G] (u v : G) := (u*v)*(v*u)⁻¹

private lemma swap_eval (A : Table d r) (u v : Model A) :
    swapWord u v = central A (B A u.x v.x + B A v.x u.x) := by
  apply (mul_inv_eq_iff_eq_mul).2
  apply Model.ext
  · change u.x + v.x = 0 + (v.x + u.x)
    rw [zero_add, add_comm]
  · change u.z + v.z + _ = (_ + _) + (v.z + u.z + _) + B A 0 _
    rw [B_zero_l, add_zero]
    have ha := double_zero (B A v.x u.x)
    calc
      _ = (u.z + v.z + B A u.x v.x) + (B A v.x u.x + B A v.x u.x) := by rw [ha, add_zero]
      _ = _ := by abel

private lemma map_swap {G H : Type*} [Group G] [Group H] (e : G ≃* H) (u v : G) :
    e (swapWord u v) = swapWord (e u) (e v) := by simp [swapWord]


-- Two markings agree on the central space if their generator images agree modulo it.
private lemma central_agree {A D C : Table d r} (hr : r ≤ d)
    (e : Model A ≃* Model C) (f : Model D ≃* Model C)
    (h : ∀ i, (e (gen A i)).x = (f (gen D i)).x) (z : V r) :
    e (central A z) = f (central D z) := by
  have hb (j : Fin r) : e (central A (unitVec j)) = f (central D (unitVec j)) := by
    let i : Fin d := ⟨j.val, by omega⟩
    have hs (K : Table d r) : entry K i i = unitVec j := by simp [entry, i, j.isLt]
    calc
      _ = e ((gen A i)^2) := by rw [gen_square, hs]
      _ = f ((gen D i)^2) := by rw [map_pow, map_pow, square, square, h]
      _ = _ := by rw [gen_square, hs]
  let summand (i : Fin r) : V r := if z i = 0 then 0 else unitVec i
  have decomp : ∑ i, summand i = z := by
    funext k
    simp only [Finset.sum_apply, summand, apply_ite (fun t : V r => t k), Pi.zero_apply, unitVec]
    rw [Finset.sum_eq_single k (by intro b _ hb; simp [hb]) (by simp)]
    have hz : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hz (z k) with h | h <;> simp [h]
  have hs (s : Finset (Fin r)) :
      e (central A (∑ i ∈ s, summand i)) = f (central D (∑ i ∈ s, summand i)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      exact (map_one e).trans (map_one f).symm
    | @insert i s hi ih =>
      rw [sum_insert hi, central_add, central_add, map_mul, map_mul, ih]
      congr 1
      by_cases hz : z i = 0
      · simp only [summand, hz, ite_true]
        exact (map_one e).trans (map_one f).symm
      · simpa [summand, hz] using hb i
  simpa only [decomp] using hs univ

private lemma marking_injective {A D C : Table d r} (hr : r ≤ d)
    (e : Model A ≃* Model C) (f : Model D ≃* Model C)
    (h : ∀ i, (e (gen A i)).x = (f (gen D i)).x) : A = D := by
  have recover (s : Slots d r) (hs : e (central A (A s)) = f (central D (D s))) :
      A s = D s := by
    rw [← central_agree hr e f h (D s)] at hs
    exact congrArg Model.z (e.injective hs)
  funext s
  apply recover
  rcases s with ⟨j,i⟩ | k
  · let l : Fin d := ⟨i.val, by have := i.isLt; omega⟩
    have word (K : Table d r) : swapWord (gen K l) (gen K j) = central K (K (.inl ⟨j,i⟩)) := by
      rw [swap_eval]
      change central K (B K (unitVec l) (unitVec j) + B K (unitVec j) (unitVec l)) = _
      have hlt : l.val < j.val := i.isLt
      have hgt : ¬j.val < l.val := by omega
      have hne : j ≠ l := (Fin.ne_of_lt hlt).symm
      simp [B_units, entry, hlt, hgt, hne, l]
    rw [← word A, ← word D, map_swap, map_swap, swap_eval, swap_eval, h, h]
  · let i : Fin d := ⟨k.val + r, by have := k.isLt; omega⟩
    have hs (K : Table d r) : entry K i i = K (.inr k) := by
      have hge : ¬i.val < r := by dsimp [i]; omega
      simp [entry, hge, i]
    rw [← hs A, ← hs D, ← gen_square, ← gen_square, map_pow, map_pow, square, square, h]

private def classOf (A : Table d r) : GroupClass :=
  Quotient.mk _ (FiniteGrp.of (Model A))

private lemma model_card (A : Table d r) : Nat.card (Model A) = 2 ^ (d+r) := by
  let e : Model A ≃ V d × V r :=
    ⟨fun u => (u.x,u.z), fun p => ⟨p.1,p.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, pow_add]
  simp [V]

open scoped Classical in
private lemma fibre_bound (hr : r ≤ d) (C : Table d r) :
    (univ.filter fun A : Table d r => classOf A = classOf C).card ≤ 2 ^ (d*d) := by
  classical
  let S := univ.filter fun A : Table d r => classOf A = classOf C
  have iso (A : S) : Nonempty (FiniteGrp.of (Model A.val) ≅ FiniteGrp.of (Model C)) :=
    Quotient.exact (mem_filter.mp A.property).2
  let e (A : S) : Model A.val ≃* Model C := toEquiv (iso A).some
  let mark (A : S) (i : Fin d) : V d := (e A (gen A.val i)).x
  have inj : Function.Injective mark := fun a b h =>
    Subtype.ext (marking_injective hr (e a) (e b) (congrFun h))
  have hc := Fintype.card_le_of_injective mark inj
  rw [Fintype.card_coe] at hc
  simpa [S, V, ← pow_mul] using hc

/-- The square and commutator entries give this many marked binary group tables.
An isomorphism class absorbs at most 2^(d²) of them. -/
theorem table_lower_bound (d r : ℕ) (hr : r ≤ d) :
    2 ^ (r * (d * (d - 1) / 2 + (d-r))) ≤ 2 ^ (d*d) * g (2 ^ (d+r)) := by
  classical
  let im := (univ : Finset (Table d r)).image classOf
  have hc := card_le_mul_card_image (f := classOf) (univ : Finset (Table d r)) (2^(d*d))
    (by
      intro c hc
      obtain ⟨C, _, rfl⟩ := mem_image.mp hc
      exact fibre_bound hr C)
  have hi : (↑im : Set GroupClass) ⊆ classes (2^(d+r)) := by
    intro c hc
    obtain ⟨A, _, rfl⟩ := mem_image.mp hc
    exact ⟨FiniteGrp.of (Model A), model_card A, rfl⟩
  have hcard : im.card ≤ g (2^(d+r)) := by
    simpa [g] using Set.ncard_le_ncard hi (finite_classes _)
  have hslots : Fintype.card (Slots d r) = d * (d-1) / 2 + (d-r) := by
    simp [Slots]
    simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (sum_range_id d)
  have ht : Fintype.card (Table d r) = 2 ^ (r * (d * (d-1) / 2 + (d-r))) := by
    simp [Table, V, hslots, pow_mul]
  rw [← ht]
  exact (by simpa [im] using hc : Fintype.card (Table d r) ≤ 2^(d*d) * im.card).trans
    (Nat.mul_le_mul_left _ hcard)


private lemma twice_triangle (d : ℕ) : d * (d - 1) / 2 * 2 + d = d*d := by
  rw [← sum_range_id, sum_range_id_mul_two]
  cases d with
  | zero => decide
  | succ d => simp; ring

private lemma exponent_budget (s t : ℕ) (ht : t < 3) :
    let d := 2*s + t
    let m := 3*s + t
    2*m^3 + 27*(d*d) ≤ 12*m^2 + 27*(m+1) + 27*(s*(d*(d-1)/2 + (d-s))) := by
  dsimp only
  have h := congrArg (fun x => s*x) (twice_triangle (2*s+t))
  have hsub : 2*s+t-s = s+t := by omega
  rw [hsub]
  interval_cases t <;> nlinarith only [h, Nat.zero_le s]

/-- A cubic lower bound with the quadratic term retained, uniformly at every exponent. -/
theorem cubic_lower_bound (m : ℕ) :
    2^(2*m^3) ≤ 2^(12*m^2 + 27*(m+1)) * g (2^m)^27 := by
  let s := m / 3
  let t := m % 3
  let d := 2*s + t
  have ht : t < 3 := Nat.mod_lt _ (by decide)
  have hm : 3*s+t = m := Nat.div_add_mod m 3
  have hd : d+s = m := by dsimp [d]; omega
  let b := s*(d*(d-1)/2 + (d-s))
  let loss := 12*m^2 + 27*(m+1)
  have h := table_lower_bound d s (by dsimp [d]; omega)
  rw [hd] at h
  change 2^b ≤ 2^(d*d) * g (2^m) at h
  have hpow := Nat.pow_le_pow_left h 27
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hbudget := exponent_budget s t ht
  change 2*(3*s+t)^3 + 27*(d*d) ≤ 12*(3*s+t)^2 + 27*((3*s+t)+1) + 27*b at hbudget
  rw [hm] at hbudget
  have hcomp : 2 ^ (2*m^3) * 2 ^ (d*d*27) ≤
      (2^loss * g (2^m)^27) * 2^(d*d*27) := by
    calc
      _ = 2 ^ (2*m^3 + d*d*27) := (pow_add ..).symm
      _ ≤ 2 ^ (loss + b*27) := Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_comm (d*d) 27, Nat.mul_comm b 27]
        exact hbudget)
      _ = 2^loss * 2^(b*27) := pow_add ..
      _ ≤ 2^loss * (2^(d*d*27) * g (2^m)^27) := Nat.mul_le_mul_left _ hpow
      _ = _ := (congrArg (fun z => 2^loss * z) (Nat.mul_comm _ _)).trans (Nat.mul_assoc ..).symm
  exact Nat.le_of_mul_le_mul_right hcomp (by positivity)

end DyadicGroupCount.BinaryTables
