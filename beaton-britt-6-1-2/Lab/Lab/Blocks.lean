module
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Perm

/-! # Intervals forced by a set of rising adjacencies

The classes of the equivalence closure depend only on the marked edges.
A cut between two positions of one class has a forced edge across it.
-/
@[expose] public section
namespace Lab

open Relation

variable {n : ℕ} {r : Fin n → Fin n → Prop} {p : Equiv.Perm (Fin n)}

def Realizes (r : Fin n → Fin n → Prop) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y, r x y → (p y).val = (p x).val + 1

private theorem across (hp : Realizes r p) {a b t : Fin n} (h : EqvGen r a b)
    (ha : p a ≤ p t) (hb : p t < p b) : ∃ u, r t u := by
  by_contra no
  have cut : ∀ x y, EqvGen r x y → (p x ≤ p t ↔ p y ≤ p t) := by
    intro x y hxy
    induction hxy with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
    | rel x y e =>
      have hn : p x ≠ p t := by
        intro eq
        have := p.injective eq
        subst x
        exact no ⟨y, e⟩
      have he := hp x y e
      omega
  exact (not_le_of_gt hb) ((cut a b h).mp ha)

theorem within (hp : Realizes r p) (hr : ∀ x y, r x y → x < y)
    {a b : Fin n} (h : EqvGen r a b) (lt : p a < p b) : a < b := by
  obtain ⟨u, hu⟩ := across hp h le_rfl lt
  have he := hp a u hu
  have hau := hr a u hu
  by_cases eq : p u = p b
  · exact (p.injective eq) ▸ hau
  have hub : EqvGen r u b := .trans _ _ _ (.symm _ _ (.rel _ _ hu)) h
  exact lt_trans hau (within hp hr hub (by omega))
termination_by (p b).val - (p a).val
decreasing_by omega

theorem convex_block (hp : Realizes r p) {a b t : Fin n} (h : EqvGen r a b)
    (ha : p a < p t) (hb : p t < p b) : EqvGen r a t := by
  obtain ⟨u, hu⟩ := across hp h le_rfl (ha.trans hb)
  have he := hp a u hu
  have hau : EqvGen r a u := .rel _ _ hu
  by_cases eq : p u = p t
  · exact (p.injective eq) ▸ hau
  have hub : EqvGen r u b := .trans _ _ _ (.symm _ _ hau) h
  exact .trans _ _ _ hau (convex_block hp hub (by omega) hb)
termination_by (p t).val - (p a).val
decreasing_by omega

/-- Keep comparisons inside one interval and reverse all others. -/
def Flip (r : Fin n → Fin n → Prop) (p : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  (EqvGen r a b ∧ p a < p b) ∨ (¬ EqvGen r a b ∧ p b < p a)

theorem flip_trans (hp : Realizes r p) (a b c : Fin n)
    (hab : Flip r p a b) (hbc : Flip r p b c) : Flip r p a c := by
  rcases hab with ⟨ab, h⟩ | ⟨ab, h⟩ <;> rcases hbc with ⟨bc, k⟩ | ⟨bc, k⟩
  · exact .inl ⟨.trans _ _ _ ab bc, h.trans k⟩
  · have ac : ¬ EqvGen r a c := fun e => bc (.trans _ _ _ (.symm _ _ ab) e)
    refine .inr ⟨ac, ?_⟩
    rcases lt_trichotomy (p c) (p a) with t|t|t
    · exact t
    · exact (ac (by rw [p.injective t]; exact .refl _)).elim
    · exact (ac (convex_block hp ab t k)).elim
  · have ac : ¬ EqvGen r a c := fun e => ab (.trans _ _ _ e (.symm _ _ bc))
    refine .inr ⟨ac, ?_⟩
    rcases lt_trichotomy (p c) (p a) with t|t|t
    · exact t
    · exact (ac (by rw [p.injective t]; exact .refl _)).elim
    · exact (ab (.symm _ _ (convex_block hp bc h t))).elim
  · exact .inr ⟨fun e => bc (.symm _ _ (convex_block hp (.symm _ _ e) k h)), k.trans h⟩

theorem flip_total (a b : Fin n) (hne : a ≠ b) : Flip r p a b ∨ Flip r p b a := by
  have ne := p.injective.ne hne
  rcases ne.lt_or_gt with t | t <;> by_cases e : EqvGen r a b
  · exact .inl (.inl ⟨e, t⟩)
  · exact .inr (.inr ⟨fun h => e (.symm _ _ h), t⟩)
  · exact .inr (.inl ⟨.symm _ _ e, t⟩)
  · exact .inl (.inr ⟨e, t⟩)

variable {q : Equiv.Perm (Fin n)}

theorem flip_back (hq : ∀ a b, q a < q b ↔ Flip r p a b) (a b : Fin n) :
    p a < p b ↔ Flip r q a b := by
  unfold Flip
  rw [hq a b, hq b a]
  have hs : EqvGen r b a ↔ EqvGen r a b :=
    ⟨.symm _ _, .symm _ _⟩
  unfold Flip
  rw [hs]
  by_cases h : EqvGen r a b <;> simp [h]

theorem flip_adj (hp : Realizes r p) (hq : ∀ a b, q a < q b ↔ Flip r p a b) :
    Realizes r q := by
  intro a b e
  have d := hp a b e
  have ab : EqvGen r a b := .rel _ _ e
  have lt : q a < q b := (hq a b).mpr (.inl ⟨ab, by omega⟩)
  by_contra bad
  obtain ⟨t, ht⟩ := q.surjective ⟨(q a).val + 1, by omega⟩
  have hat : q a < q t := by simp only [Fin.lt_def, ht]; omega
  have htb : q t < q b := by simp only [Fin.lt_def, ht]; omega
  rcases (hq a t).mp hat with ⟨at', l⟩|⟨at', l⟩ <;>
    rcases (hq t b).mp htb with ⟨tb, u⟩|⟨tb, u⟩
  · omega
  · exact tb (.trans _ _ _ (.symm _ _ at') ab)
  · exact at' (.trans _ _ _ ab (.symm _ _ tb))
  · omega

/-- Interleaved values cannot supply two edges of a single rising block. -/
theorem separate (hp : Realizes r p) (hr : ∀ x y, r x y → x < y)
    {a b c : Fin n} (e : r a c) (hab : a < b) (hbc : b < c) : ¬ EqvGen r a b := by
  intro ab
  have bc : EqvGen r b c := .trans _ _ _ (.symm _ _ ab) (.rel _ _ e)
  have l : p a < p b := by
    rcases (p.injective.ne hab.ne).lt_or_gt with t|t
    · exact t
    · exact (hab.not_gt (within hp hr (.symm _ _ ab) t)).elim
  have u : p b < p c := by
    rcases (p.injective.ne hbc.ne).lt_or_gt with t|t
    · exact t
    · exact (hbc.not_gt (within hp hr (.symm _ _ bc) t)).elim
  have := hp a c e
  omega

end Lab
