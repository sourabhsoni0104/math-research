import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace DyadicGroupCount

open CategoryTheory Finset Filter

abbrev GroupClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def classes (n : ℕ) : Set GroupClass :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = n}

-- This unfolds to the definition of Erdos1160.g.
noncomputable def g (n : ℕ) : ℕ := (classes n).ncard

def toIso {G H : FiniteGrp.{0}} (e : G ≃* H) : G ≅ H where
  hom := FiniteGrp.ofHom e.toMonoidHom
  inv := FiniteGrp.ofHom e.symm.toMonoidHom
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

def toEquiv {G H : FiniteGrp.{0}} (i : G ≅ H) : G ≃* H where
  toFun := i.hom
  invFun := i.inv
  left_inv := fun x => ConcreteCategory.congr_hom i.hom_inv_id x
  right_inv := fun x => ConcreteCategory.congr_hom i.inv_hom_id x
  map_mul' := map_mul i.hom.hom.hom

theorem finite_classes (n : ℕ) : (classes n).Finite := by
  let : Finite (Group (Fin n)) := Finite.of_injective
    (fun s : Group (Fin n) => @Mul.mul (Fin n) s.toMul)
    (fun s t h => @Group.ext _ s t h)
  let bundle (s : Group (Fin n)) : GroupClass := by
    letI := s
    exact Quotient.mk _ (FiniteGrp.of (Fin n))
  apply (Set.finite_range bundle).subset
  rintro _ ⟨G, hG, rfl⟩
  let e := (Finite.equivFinOfCardEq (α := G) hG).symm
  exact ⟨e.group, Quotient.sound ⟨toIso (G := @FiniteGrp.of (Fin n) e.group _) (H := G) e.mulEquiv⟩⟩

private abbrev C₃ := Multiplicative (ZMod 3)

private theorem card_three : Nat.card C₃ = 3 := by
  change Nat.card (ZMod 3) = 3
  simp

private def triple : GroupClass → GroupClass :=
  Quotient.map (fun G : FiniteGrp.{0} => FiniteGrp.of (G × C₃)) (by
    rintro G H ⟨i⟩
    exact ⟨toIso ((toEquiv i).prodCongr (MulEquiv.refl C₃))⟩)

-- Project an isomorphism between the products onto the first factor.
-- A kernel element has order dividing both 3 and the order of G.
private theorem cancel_three {G H : FiniteGrp.{0}} {k : ℕ}
    (hG : Nat.card G = 2 ^ k) (hH : Nat.card H = 2 ^ k)
    (e : (G × C₃) ≃* (H × C₃)) : Nonempty (G ≅ H) := by
  let f := (MonoidHom.fst H C₃).comp (e.toMonoidHom.comp (MonoidHom.inl G C₃))
  refine ⟨toIso (MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2
    ⟨(injective_iff_map_eq_one f).2 ?_, hG.trans hH.symm⟩))⟩
  intro x hx
  change (e (x, 1)).1 = 1 at hx
  have h₃ : (e (x, 1)).2 ^ 3 = 1 := by
    simpa only [card_three] using (pow_card_eq_one' (x := (e (x, 1)).2))
  have he : (e (x, 1)) ^ 3 = 1 := by
    apply Prod.ext
    · change (e (x, 1)).1 ^ 3 = 1
      rw [hx, one_pow]
    · exact h₃
  have hprod : (x, (1 : C₃)) ^ 3 = 1 := e.injective (by rw [map_pow, map_one]; exact he)
  have hx₃ : x ^ 3 = 1 := congrArg Prod.fst hprod
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes (((by decide : Nat.Coprime 2 3).pow_left k))
    (hG ▸ orderOf_dvd_natCard x) (orderOf_dvd_of_pow_eq_one hx₃)

theorem count_le_triple (k : ℕ) : g (2 ^ k) ≤ g (3 * 2 ^ k) := by
  apply Set.ncard_le_ncard_of_injOn triple _ _ (finite_classes _)
  · rintro _ ⟨G, hG, rfl⟩
    refine ⟨FiniteGrp.of (G × C₃), ?_, rfl⟩
    change Nat.card (G × C₃) = 3 * 2 ^ k
    rw [Nat.card_prod, card_three, show Nat.card G = 2 ^ k from hG, mul_comm]
  · rintro _ ⟨G, hG, rfl⟩ _ ⟨H, hH, rfl⟩ h
    obtain ⟨i⟩ : Nonempty (FiniteGrp.of (G × C₃) ≅ FiniteGrp.of (H × C₃)) := Quotient.exact h
    exact Quotient.sound (cancel_three hG hH (toEquiv i))


private def powers (t : ℕ) : Finset ℕ := (range t).image (fun k => 2 ^ k)

private def cutoffOrders (m : ℕ) : Finset ℕ := Icc 1 (3 * 2 ^ m)

/-- The orders up to 3·2^m with every power of two removed. -/
def mixedOrders (m : ℕ) : Finset ℕ := cutoffOrders m \ powers (m + 2)

private lemma sum_powers (t : ℕ) :
    ∑ n ∈ powers t, g n = ∑ k ∈ range t, g (2 ^ k) :=
  sum_image (Nat.pow_right_injective (by decide : 2 ≤ 2)).injOn

private lemma triple_in_mixed (m k : ℕ) (hk : k ≤ m) :
    3 * 2 ^ k ∈ mixedOrders m := by
  refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt (by positivity),
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hk)⟩, ?_⟩
  rintro hn
  obtain ⟨j, _, hj⟩ := mem_image.mp hn
  have hdiv : 3 ∣ (2 : ℕ) ^ j := hj ▸ dvd_mul_right 3 _
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hdiv)

private lemma old_powers_le_mixed (m : ℕ) :
    ∑ k ∈ range (m + 1), g (2 ^ k) ≤ ∑ n ∈ mixedOrders m, g n := by
  let f (k : ℕ) := 3 * 2 ^ k
  have hf : Function.Injective f := fun a b h =>
    Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa [f] using h)
  calc
    _ ≤ ∑ k ∈ range (m + 1), g (f k) := sum_le_sum (fun k _ => count_le_triple k)
    _ = ∑ n ∈ (range (m + 1)).image f, g n := (sum_image hf.injOn).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; omega)
      intro n hn
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
      exact triple_in_mixed m k (by simpa using hk)

private lemma power_partition (m : ℕ) :
    ∑ n ∈ mixedOrders m, g n + (∑ k ∈ range (m + 1), g (2 ^ k)) + g (2 ^ (m + 1)) =
      ∑ n ∈ cutoffOrders m, g n := by
  have hsub : powers (m + 2) ⊆ cutoffOrders m := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    have h := Nat.pow_le_pow_right (n := 2) (by decide)
      (show k ≤ m + 1 by have := mem_range.mp hk; omega)
    rw [pow_succ] at h
    exact mem_Icc.mpr ⟨Nat.succ_le_of_lt (by positivity), by omega⟩
  have h := sum_sdiff (f := g) hsub
  rw [sum_powers, sum_range_succ] at h
  simpa [mixedOrders, add_assoc] using h

/-- At any exponent, all smaller groups together number at most twice the
non-2-groups at the enlarged cutoff. -/
theorem smaller_le_twice_mixed (m : ℕ) :
    ∑ n ∈ Ico 1 (2 ^ (m + 1)), g n ≤ 2 * ∑ n ∈ mixedOrders m, g n := by
  let small := Ico 1 (2 ^ (m + 1))
  have hsub : powers (m + 1) ⊆ small := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    exact mem_Ico.mpr ⟨Nat.succ_le_of_lt (by positivity), Nat.pow_lt_pow_right (by decide) (mem_range.mp hk)⟩
  have hmixed : small \ powers (m + 1) ⊆ mixedOrders m := by
    intro n hn
    obtain ⟨hn, hnot⟩ := mem_sdiff.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hlo, ?_⟩, ?_⟩
    · rw [pow_succ] at hhi
      omega
    · rintro hp
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
      have hj' : j < m + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hhi
      exact hnot (mem_image.mpr ⟨j, mem_range.mpr hj', rfl⟩)
  have h := sum_sdiff (f := g) hsub
  rw [sum_powers] at h
  have a := sum_le_sum_of_subset_of_nonneg (f := g) hmixed (by intros; omega)
  have b := old_powers_le_mixed m
  change (∑ n ∈ small, g n) ≤ _
  omega

/-- A single strict three-quarters majority of 2-groups suffices at this cutoff. -/
theorem strict_of_quarter (m : ℕ)
    (h : 4 * (∑ n ∈ mixedOrders m, g n) < ∑ n ∈ Icc 1 (3 * 2 ^ m), g n) :
    ∑ n ∈ Ico 1 (2 ^ (m + 1)), g n < g (2 ^ (m + 1)) := by
  change 4 * _ < ∑ n ∈ cutoffOrders m, g n at h
  have a := old_powers_le_mixed m
  have b := power_partition m
  have c := smaller_le_twice_mixed m
  omega

theorem eventual_of_quarter
    (h : ∀ᶠ m : ℕ in atTop,
      4 * (∑ n ∈ mixedOrders m, g n) < ∑ n ∈ Icc 1 (3 * 2 ^ m), g n) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨M + 1, ?_⟩
  rintro (_ | m) hm
  · omega
  · exact (strict_of_quarter m (hM m (by omega))).le


/-- The number of isomorphism classes of 2-groups of order at most x. -/
noncomputable def twoCount (x : ℕ) : ℕ := by
  classical
  exact ∑ n ∈ (Icc 1 x).filter (fun n => ∃ k : ℕ, n = 2 ^ k), g n

private theorem twoCount_at_cutoff (m : ℕ) :
    twoCount (3 * 2 ^ m) = ∑ k ∈ range (m + 2), g (2 ^ k) := by
  classical
  rw [← sum_powers]
  unfold twoCount
  congr 1
  ext n
  simp only [mem_filter, mem_Icc, powers, mem_image, mem_range]
  constructor
  · rintro ⟨⟨_, hn⟩, k, rfl⟩
    refine ⟨k, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ?_, rfl⟩
    have hp : 0 < (2 : ℕ) ^ m := by positivity
    rw [pow_succ, pow_succ]
    omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨Nat.succ_le_of_lt (by positivity), ?_⟩, k, rfl⟩
    have h := Nat.pow_le_pow_right (n := 2) (by decide) (show k ≤ m + 1 by omega)
    rw [pow_succ] at h
    omega

open scoped Topology

/-- A qualitative asymptotic density suffices, without a rate or an estimate
for groups of any specified order. -/
theorem eventual_of_two_group_density
    (density : Tendsto
      (fun x : ℕ => (twoCount x : ℝ) / ((∑ n ∈ Icc 1 x, g n : ℕ) : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) := by
  apply eventual_of_quarter
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 density).1 (3/4 : ℝ) (by norm_num))
  refine eventually_atTop.2 ⟨N, fun m hm => ?_⟩
  have hm' : m < (2 : ℕ) ^ m := Nat.lt_two_pow_self
  let total := ∑ n ∈ Icc 1 (3 * 2 ^ m), g n
  have frac : (3/4 : ℝ) < (twoCount (3 * 2 ^ m) : ℝ) / total := hN _ (by omega)
  have htotal : 0 < total := by
    by_contra! hz
    have heq : total = 0 := by omega
    simp [heq] at frac
    linarith
  have h := (lt_div_iff₀ (show (0 : ℝ) < total by exact_mod_cast htotal)).mp frac
  have hreal : (3 : ℝ) * total < 4 * twoCount (3 * 2 ^ m) := by linarith
  have hint : 3 * total < 4 * twoCount (3 * 2 ^ m) := by exact_mod_cast hreal
  rw [twoCount_at_cutoff, sum_range_succ] at hint
  have hpart := power_partition m
  change _ = total at hpart
  change _ < total
  omega

end DyadicGroupCount
