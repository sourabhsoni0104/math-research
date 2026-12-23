module
public import Lab.Statement
public import Lab.Blocks
public import Lab.Ranking
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-! # Reversal of blocks for marked occurrences of 13-24 and 24-13

An occurrence is marked by its four values. For each fixed set of marks
the reversal is a bijection. Inclusion-exclusion removes the markings.
-/
@[expose] public noncomputable section
namespace Lab

open Relation Finset
open scoped Classical

abbrev Mark (n : ℕ) := Fin n × Fin n × Fin n × Fin n

variable {n : ℕ}

def occurs (fwd : Bool) (p : Equiv.Perm (Fin n)) (v : Mark n) : Prop :=
  let (a, b, c, d) := v
  a < b ∧ b < c ∧ c < d ∧
    (p c).val = (p a).val + 1 ∧ (p d).val = (p b).val + 1 ∧
    (if fwd then p c < p b else p d < p a)

def event (fwd : Bool) (v : Mark n) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun p => occurs fwd p v)

def forced (s : Finset (Mark n)) (x y : Fin n) : Prop :=
  ∃ a b c d, (a, b, c, d) ∈ s ∧ ((x = a ∧ y = c) ∨ (x = b ∧ y = d))

private lemma mem_all_events {α ι : Type} [Fintype α] [DecidableEq α] {s : Finset ι} {f : ι → Finset α}
    {p : α} : p ∈ s.inf f ↔ ∀ i ∈ s, p ∈ f i := by
  by_cases h : s.Nonempty
  · rw [← Finset.inf'_eq_inf h, Finset.mem_inf']
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

private lemma marked {s : Finset (Mark n)} {fwd : Bool} {p : Equiv.Perm (Fin n)} :
    p ∈ s.inf (event fwd) ↔ ∀ v ∈ s, occurs fwd p v := by
  rw [mem_all_events]
  simp only [ event, mem_filter, mem_univ, true_and]

private lemma constraints {s : Finset (Mark n)} {fwd : Bool} {p : Equiv.Perm (Fin n)}
    (h : p ∈ s.inf (event fwd)) :
    Realizes (forced s) p ∧ (∀ x y, forced s x y → x < y) := by
  have both : ∀ x y, forced s x y → (p y).val = (p x).val + 1 ∧ x < y := by
    rintro x y ⟨a, b, c, d, hv, eq⟩
    obtain ⟨ab, bc, cd, ac, bd, _⟩ := marked.mp h (a, b, c, d) hv
    rcases eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · exact ⟨ac, ab.trans bc⟩
    · exact ⟨bd, bc.trans cd⟩
  exact ⟨fun x y e => (both x y e).1, fun x y e => (both x y e).2⟩

private lemma reverse_exists {s : Finset (Mark n)} {fwd : Bool} {p : Equiv.Perm (Fin n)}
    (h : p ∈ s.inf (event fwd)) :
    ∃ q ∈ s.inf (event (!fwd)), ∀ a b, q a < q b ↔ Flip (forced s) p a b := by
  obtain ⟨hp, hr⟩ := constraints h
  obtain ⟨q, hq⟩ := rank_exists (Flip (forced s) p)
    (by intro a; simp [Flip]) (flip_trans hp) (fun _ _ => flip_total _ _)
  have adj := flip_adj hp hq
  refine ⟨q, marked.mpr ?_, hq⟩
  rintro ⟨a, b, c, d⟩ hv
  obtain ⟨ab, bc, cd, ac, bd, order⟩ := marked.mp h (a, b, c, d) hv
  have e : forced s a c := ⟨a, b, c, d, hv, .inl ⟨rfl, rfl⟩⟩
  have f : forced s b d := ⟨a, b, c, d, hv, .inr ⟨rfl, rfl⟩⟩
  have ne := separate hp hr e ab bc
  refine ⟨ab, bc, cd, adj a c e, adj b d f, ?_⟩
  cases fwd
  · change p d < p a at order
    change q c < q b
    exact (hq c b).mpr (.inr ⟨fun cb => ne (.trans _ _ _ (.rel _ _ e) cb), by omega⟩)
  · change p c < p b at order
    change q d < q a
    exact (hq d a).mpr (.inr ⟨fun da =>
      ne (.symm _ _ (.trans _ _ _ (.rel _ _ f) da)), by omega⟩)

theorem marked_count (s : Finset (Mark n)) :
    (s.inf (event true)).card = (s.inf (event false)).card := by
  choose f hf hfo using fun p (hp : p ∈ s.inf (event true)) => reverse_exists hp
  choose g hg hgo using fun q (hq : q ∈ s.inf (event false)) => reverse_exists hq
  refine card_bij' f g hf hg ?_ ?_
  · intro p hp
    exact rank_unique _ _ (fun a b =>
      (hgo _ (hf p hp) a b).trans (flip_back (hfo p hp) a b).symm)
  · intro q hq
    exact rank_unique _ _ (fun a b =>
      (hfo _ (hg q hq) a b).trans (flip_back (hgo q hq) a b).symm)

private theorem excluded (fwd : Bool) (n : ℕ) :
    avoidCount n (if fwd then contains1324 else contains2413) =
      (univ.inf fun v : Mark n => (event fwd v)ᶜ).card := by
  unfold avoidCount
  congr 1
  ext p
  rw [mem_all_events]
  cases fwd <;> simp [event, occurs, contains1324, contains2413] <;>
    exact ⟨fun h a b c d ab bc => h a b ab c bc d, fun h a b ab c bc d => h a b c d ab bc⟩

theorem main_theorem : Conjecture := by
  intro n
  rw [show avoidCount n contains1324 = _ from excluded true n,
      show avoidCount n contains2413 = _ from excluded false n]
  apply Nat.cast_injective (R := ℤ)
  rw [inclusion_exclusion_card_inf_compl univ (event true),
      inclusion_exclusion_card_inf_compl univ (event false)]
  exact sum_congr rfl (fun s _ => by rw [marked_count s])

end Lab
