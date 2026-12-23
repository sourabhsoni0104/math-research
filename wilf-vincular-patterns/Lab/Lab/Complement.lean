import Lab.Statement

/-! # From the normalized 3-14-2 test to a direct 2-41-3 test -/
namespace Lab

def avoids2413 (p : Word) : Prop :=
  ∀ (l r : Word) (x y : ℕ), p = l ++ x :: y :: r →
    ¬ ∃ a ∈ l, ∃ b ∈ r, y < a ∧ a < b ∧ b < x

open scoped Classical

noncomputable def count2413 (n : ℕ) : ℕ :=
  (((List.range n).permutations).filter fun p => decide (avoids2413 p)).length

private def complement (n i : ℕ) : ℕ := n - 1 - i

private theorem complement_bound {n i : ℕ} (hi : i < n) : complement n i < n := by
  unfold complement
  omega

private theorem complement_twice {n i : ℕ} (hi : i < n) :
    complement n (complement n i) = i := by
  unfold complement
  omega

private theorem complement_lt_iff {n i j : ℕ} (hi : i < n) (hj : j < n) :
    complement n i < complement n j ↔ j < i := by
  unfold complement
  omega

private theorem complement_range (n : ℕ) :
    ((List.range n).map (complement n)).Perm (List.range n) := by
  have hnodup : ((List.range n).map (complement n)).Nodup := by
    apply List.nodup_range.map_on
    intro i hi j hj he
    have he' := congrArg (complement n) he
    rwa [complement_twice (List.mem_range.mp hi), complement_twice (List.mem_range.mp hj)] at he'
  apply (List.perm_ext_iff_of_nodup hnodup List.nodup_range).mpr
  intro i
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact complement_bound hj
  · intro hi
    exact ⟨complement n i, complement_bound hi, complement_twice hi⟩

private theorem bad_complement {n x y : ℕ} {l r : Word}
    (hbound : ∀ i ∈ l ++ x :: y :: r, i < n) :
    Bad true x y l r ↔
      ∃ a ∈ l.map (complement n), ∃ b ∈ r.map (complement n),
        complement n y < a ∧ a < b ∧ b < complement n x := by
  simp only [List.forall_mem_append, List.forall_mem_cons] at hbound
  obtain ⟨hl, hx, hy, hr⟩ := hbound
  change (∃ a ∈ l, ∃ b ∈ r, x < b ∧ b < a ∧ a < y) ↔ _
  simp only [List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, hxb, hba, hay⟩
    have ha' := hl a ha
    have hb' := hr b hb
    exact ⟨complement n a, ⟨a, ha, rfl⟩, complement n b, ⟨b, hb, rfl⟩,
      (complement_lt_iff hy ha').mpr hay, (complement_lt_iff ha' hb').mpr hba,
      (complement_lt_iff hb' hx).mpr hxb⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hya, hab, hbx⟩
    have ha' := hl a ha
    have hb' := hr b hb
    exact ⟨a, ha, b, hb, (complement_lt_iff hb' hx).mp hbx,
      (complement_lt_iff ha' hb').mp hab, (complement_lt_iff hy ha').mp hya⟩

private theorem avoid_complement {n : ℕ} {p : Word} (hbound : ∀ i ∈ p, i < n) :
    Avoid true false p ↔ avoids2413 (p.map (complement n)) := by
  constructor
  · intro h l r x y he hbad
    obtain ⟨l', s, hp, rfl, hs⟩ := List.map_eq_append_iff.mp he
    obtain ⟨x', t, rfl, rfl, ht⟩ := List.map_eq_cons_iff.mp hs
    obtain ⟨y', r', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp ht
    exact h l' r' x' y' hp ((bad_complement (hp ▸ hbound)).mpr hbad)
  · intro h l r x y hp hbad
    have he := congrArg (List.map (complement n)) hp
    rw [List.map_append] at he
    exact h _ _ _ _ he ((bad_complement (hp ▸ hbound)).mp hbad)

theorem literal_count (n : ℕ) : countAvoid n true false = count2413 n := by
  have hperm : ((List.range n).permutations.map (List.map (complement n))).Perm
      (List.range n).permutations := by
    rw [List.map_permutations]
    exact (complement_range n).permutations
  have hlen := (hperm.filter (fun p => decide (avoids2413 p))).length_eq
  rw [List.filter_map, List.length_map] at hlen
  unfold countAvoid count2413
  simp only [Bool.false_eq_true, ite_false]
  rw [← hlen]
  congr 1
  apply List.filter_congr
  intro p hp
  have hbound : ∀ i ∈ p, i < n := fun i hi =>
    List.mem_range.mp ((List.mem_permutations.mp hp).subset hi)
  exact decide_eq_decide.mpr (avoid_complement hbound)

end Lab
