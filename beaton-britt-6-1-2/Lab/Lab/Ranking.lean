module

public import Mathlib.Order.Preorder.Finite

/-!
# Ranking finite strict total orders

A strict total order on `Fin n` determines a unique permutation assigning its ranks.
-/

@[expose] public section

namespace Lab

theorem rank_exists {n : ℕ} (r : Fin n → Fin n → Prop)
    (irrefl : ∀ a, ¬ r a a)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (total : ∀ a b, a ≠ b → r a b ∨ r b a) :
    ∃ p : Equiv.Perm (Fin n), ∀ a b, p a < p b ↔ r a b := by
  classical
  let predecessors (a : Fin n) := Finset.univ.filter (fun b => r b a)
  have mem_predecessors (a b : Fin n) : b ∈ predecessors a ↔ r b a := by
    simp [predecessors]
  have self_not_mem (a : Fin n) : a ∉ predecessors a :=
    fun ha => irrefl a ((mem_predecessors a a).mp ha)
  let rank (a : Fin n) : Fin n :=
    ⟨(predecessors a).card, by
      simpa only [Fintype.card_fin] using Finset.card_lt_univ_of_notMem (self_not_mem a)⟩
  have rank_lt {a b : Fin n} (hab : r a b) : rank a < rank b := by
    change (predecessors a).card < (predecessors b).card
    have hsub : predecessors a ⊆ predecessors b := by
      intro x hx
      exact (mem_predecessors b x).mpr (trans x a b ((mem_predecessors a x).mp hx) hab)
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨a, (mem_predecessors b a).mpr hab, self_not_mem a⟩)
  have hinj : Function.Injective rank := by
    intro a b hab
    by_contra hne
    rcases total a b hne with h | h
    · exact (ne_of_lt (rank_lt h)) hab
    · exact (ne_of_lt (rank_lt h)) hab.symm
  refine ⟨Equiv.ofBijective rank (Finite.injective_iff_bijective.mp hinj), fun a b => ?_⟩
  change rank a < rank b ↔ r a b
  refine ⟨fun hlt => ?_, rank_lt⟩
  have hne : a ≠ b := fun hab => (ne_of_lt hlt) (congrArg rank hab)
  exact (total a b hne).resolve_right (fun hba => lt_asymm hlt (rank_lt hba))

theorem rank_unique {n : ℕ} (p q : Equiv.Perm (Fin n))
    (h : ∀ a b, p a < p b ↔ q a < q b) : p = q := by
  have hmono : StrictMono (q ∘ p.symm) := by
    intro a b hab
    apply (h (p.symm a) (p.symm b)).mp
    simpa only [Equiv.apply_symm_apply] using hab
  apply Equiv.ext
  intro a
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    (hmono.apply_eq (x := p a)).symm

end Lab
