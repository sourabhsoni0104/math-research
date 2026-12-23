import TwoGroupLowerBound
import Mathlib.GroupTheory.FiniteAbelian.Basic

namespace DyadicGroupCount

open CategoryTheory Finset

/-- Isomorphism classes of abelian groups up to a given order. -/
def abelianClasses (x : ℕ) : Set GroupClass :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G ≤ x ∧ ∀ a b : G, a*b = b*a}

private abbrev FactorCode (m : ℕ) := Σ k : Fin (m+1), Fin k.val → Fin (2^m)

private def decodeFactors {m : ℕ} (a : FactorCode m) : GroupClass :=
  Quotient.mk _ (FiniteGrp.of ((i : Fin a.1.val) → Multiplicative (ZMod ((a.2 i).val+1))))

private theorem abelian_covered (m : ℕ) : abelianClasses (2^m) ⊆ Set.range (@decodeFactors m) := by
  classical
  rintro _ ⟨G, ⟨hG, hcomm⟩, rfl⟩
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  obtain ⟨ι, fi, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  have hprod : (∏ i, n i) = Nat.card G := by
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]
    apply prod_congr rfl
    intro i _
    change n i = Nat.card (ZMod (n i))
    simp
  have hk : Fintype.card ι ≤ m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2 ^ Fintype.card ι = ∏ _i : ι, 2 := by simp
      _ ≤ ∏ i, n i := Finset.prod_le_prod (fun i _ => hn i)
      _ ≤ 2 ^ m := hprod ▸ hG
  have hb (i : ι) : n i ≤ 2^m := by
    calc
      _ ≤ ∏ j, n j := single_le_prod (fun j _ => (hn j).le) (mem_univ i)
      _ ≤ _ := hprod ▸ hG
  let order := Fintype.equivFin ι
  let code (i : Fin (Fintype.card ι)) : Fin (2^m) :=
    ⟨n (order.symm i)-1, by have := hb (order.symm i); have := hn (order.symm i); omega⟩
  let a : FactorCode m := ⟨⟨Fintype.card ι, by omega⟩, code⟩
  refine ⟨a, Eq.symm (Quotient.sound ⟨toIso (G := G) (H := FiniteGrp.of
    ((i : Fin (Fintype.card ι)) → Multiplicative (ZMod ((code i).val+1)))) ?_⟩)⟩
  have he (i : Fin (Fintype.card ι)) : (code i).val + 1 = n (order.symm i) := by
    have := hn (order.symm i)
    dsimp [code]
    omega
  have hc (i : Fin (Fintype.card ι)) :
      Multiplicative (ZMod (n (order.symm i))) ≃* Multiplicative (ZMod ((code i).val+1)) := by
    rw [he]
  let reorder : ((i : ι) → Multiplicative (ZMod (n i))) ≃*
      ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (n (order.symm j)))) :=
    { Equiv.piCongrLeft' (fun i => Multiplicative (ZMod (n i))) order with map_mul' := fun _ _ => rfl }
  exact (e.trans reorder).trans (MulEquiv.piCongrRight hc)

theorem abelian_count_upper (m : ℕ) :
    (abelianClasses (2^m)).ncard ≤ 2^(m*m + m) := by
  classical
  have h := Set.ncard_le_ncard (abelian_covered m) (Set.finite_range _)
  have hr : (Set.range (@decodeFactors m)).ncard ≤ Fintype.card (FactorCode m) := by
    rw [← Set.image_univ]
    simpa using (Set.ncard_image_le (f := @decodeFactors m) (s := Set.univ))
  have hk : Fintype.card (FactorCode m) ≤ (m+1) * (2^m)^m := by
    simp only [FactorCode, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
    calc
      _ ≤ ∑ _i : Fin (m+1), (2^m)^m := sum_le_sum (fun i _ =>
        Nat.pow_le_pow_right (by positivity) (by have := i.isLt; omega))
      _ = _ := by simp
  exact (h.trans hr).trans (hk.trans (by
    rw [pow_add, pow_mul]
    calc
      _ ≤ 2^m * (2^m)^m := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = _ := Nat.mul_comm ..))

/-- At a dyadic cutoff the proportion of abelian groups is at most 2^(-m)
even if only groups of order exactly 2^m are used in the denominator. -/
theorem abelian_negligible (m : ℕ) (hm : 32 ≤ m) :
    2^m * (abelianClasses (2^m)).ncard ≤ g (2^m) := by
  have hl := BinaryTables.cubic_lower_bound m
  have budget : 12*m^2 + 27*(m+1) + 27*(m*m+2*m) ≤ 2*m^3 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    nlinarith
  let a := 12*m^2 + 27*(m+1)
  let b := m*m+2*m
  have he : 2^a * (2^b)^27 ≤ 2^a * g (2^m)^27 := by
    apply le_trans _ hl
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rwa [Nat.mul_comm b 27]
  have hab : 2^b ≤ g (2^m) :=
    (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
      (Nat.le_of_mul_le_mul_left he (by positivity))
  calc
    _ ≤ 2^m * 2^(m*m+m) := Nat.mul_le_mul_left _ (abelian_count_upper m)
    _ = 2^b := by rw [← pow_add]; congr 1; dsimp [b]; omega
    _ ≤ _ := hab

end DyadicGroupCount
