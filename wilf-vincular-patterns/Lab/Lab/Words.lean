import Lab.Sites

/-! # Deleting the maximum and enumerating histories without repetition -/
namespace Lab
open scoped Classical

private theorem pair_sublist_iff {a b : ℕ} {l : Word} :
    [a, b].Sublist l ↔ ∃ u v w : Word, l = u ++ a :: v ++ b :: w := by
  rw [List.cons_sublist_iff]
  simp only [List.singleton_sublist]
  constructor
  · rintro ⟨p, q, rfl, ha, hb⟩
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
    obtain ⟨w, t, rfl⟩ := List.append_of_mem hb
    exact ⟨u, v ++ w, t, by simp [List.append_assoc]⟩
  · rintro ⟨u, v, w, rfl⟩
    exact ⟨u ++ [a], v ++ b :: w, by simp [List.append_assoc], by simp, by simp⟩

private theorem bad_ordered {lo hi : ℕ} {l r : Word} :
    Bad false lo hi l r ↔ ∃ a b : ℕ, [a, b].Sublist l ∧ lo < b ∧ b < a ∧ a < hi := by
  constructor
  · rintro ⟨u, v, w, a, b, h, hb, hba, ha⟩
    exact ⟨a, b, pair_sublist_iff.mpr ⟨u, v, w, h⟩, hb, hba, ha⟩
  · rintro ⟨a, b, h, hb, hba, ha⟩
    obtain ⟨u, v, w, he⟩ := pair_sublist_iff.mp h
    exact ⟨u, v, w, a, b, he, hb, hba, ha⟩

private theorem bad_lt {s : Bool} {lo hi : ℕ} {l r : Word}
    (h : Bad s lo hi l r) : lo < hi := by
  cases s with
  | false =>
    obtain ⟨_, _, _, _, _, _, hb, hba, ha⟩ := h
    exact hb.trans (hba.trans ha)
  | true =>
    obtain ⟨_, _, _, _, hb, hba, ha⟩ := h
    exact hb.trans (hba.trans ha)

private theorem bad_raise {s : Bool} {lo hi m : ℕ} {l r : Word}
    (h : Bad s lo hi l r) (hm : ∀ a ∈ l, a < hi → a < m) : Bad s lo m l r := by
  cases s with
  | false =>
    obtain ⟨u, v, w, a, b, he, hb, hba, ha⟩ := h
    exact ⟨u, v, w, a, b, he, hb, hba, hm a (by simp [he]) ha⟩
  | true =>
    obtain ⟨a, ha, b, hb, hlo, hba, hhi⟩ := h
    exact ⟨a, ha, b, hb, hlo, hba, hm a ha hhi⟩

private theorem bad_mono {s : Bool} {lo hi : ℕ} {l r l' r' : Word}
    (hl : l.Sublist l') (hr : r.Sublist r') (h : Bad s lo hi l r) :
    Bad s lo hi l' r' := by
  cases s with
  | false =>
    obtain ⟨a, b, hab, hlo, hba, hhi⟩ := bad_ordered.mp h
    exact bad_ordered.mpr ⟨a, b, hab.trans hl, hlo, hba, hhi⟩
  | true =>
    obtain ⟨a, ha, b, hb, hlo, hba, hhi⟩ := h
    exact ⟨a, hl.subset ha, b, hr.subset hb, hlo, hba, hhi⟩

private theorem bad_filter {s : Bool} {lo hi m : ℕ} {l r : Word}
    (hm : hi ≤ m) (h : Bad s lo hi l r) :
    Bad s lo hi (l.filter fun a => decide (a < m)) (r.filter fun a => decide (a < m)) := by
  cases s with
  | false =>
    obtain ⟨a, b, hab, hlo, hba, hhi⟩ := bad_ordered.mp h
    have ha := hhi.trans_le hm
    have hb := hba.trans ha
    have hs := hab.filter (fun x => decide (x < m))
    exact bad_ordered.mpr ⟨a, b, by simpa [ha, hb] using hs, hlo, hba, hhi⟩
  | true =>
    obtain ⟨a, ha, b, hb, hlo, hba, hhi⟩ := h
    have ham := hhi.trans_le hm
    exact ⟨a, by simp [ha, ham], b, by simp [hb, hba.trans ham], hlo, hba, hhi⟩

private theorem insert_pair {l r u v : Word} {m x y : ℕ}
    (eq : l ++ r = u ++ x :: y :: v) :
    (∃ u' v', l ++ m :: r = u' ++ x :: y :: v' ∧ u.Sublist u' ∧ v.Sublist v') ∨
      (l = u ++ [x] ∧ r = y :: v) := by
  rcases List.append_eq_append_iff.mp eq with ⟨a, rfl, rfl⟩ | ⟨a, rfl, h⟩
  · exact Or.inl ⟨l ++ m :: a, v, by simp [List.append_assoc],
      (List.sublist_cons_self m a).append_left l, List.Sublist.refl _⟩
  · cases a with
    | nil =>
      change x :: y :: v = r at h
      subst r
      exact Or.inl ⟨u ++ [m], v, by simp [List.append_assoc],
        List.sublist_append_left _ _, List.Sublist.refl _⟩
    | cons a t =>
      obtain ⟨rfl, ht⟩ := List.cons.inj h
      cases t with
      | nil => exact Or.inr ⟨rfl, ht.symm⟩
      | cons b t =>
        have he : y :: v = b :: (t ++ r) := ht
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact Or.inl ⟨u, t ++ m :: r, by simp [List.append_assoc],
          List.Sublist.refl _, (List.sublist_cons_self m r).append_left t⟩

private theorem avoid_adjacent (s d : Bool) (p : Word) :
    Avoid s d p ↔ ∀ (u v : Word) (x y : ℕ), p = u ++ x :: y :: v →
      ¬ Bad s (if d then y else x) (if d then x else y) u v := by
  cases d
  · rfl
  · exact ⟨fun h u v x y => h u v y x, fun h u v lo hi => h u v hi lo⟩

private theorem avoid_insert_old {s d : Bool} {l r : Word} {m : ℕ}
    (hm : ∀ a ∈ l ++ r, a < m) (h : Avoid s d (l ++ m :: r)) :
    Avoid s d (l ++ r) := by
  rw [avoid_adjacent] at h ⊢
  intro u v x y eq hb
  rcases insert_pair (m := m) eq with ⟨u', v', he, hu, hv⟩ | ⟨rfl, rfl⟩
  · exact h u' v' x y he (bad_mono hu hv hb)
  · -- If insertion splits the pair, the maximum replaces the high letter.
    cases d
    · have hy : y < m := hm y (by simp)
      exact h u (y :: v) x m (by simp [List.append_assoc])
        (bad_mono (List.Sublist.refl _) (List.sublist_cons_self _ _)
          (bad_raise hb (fun _ _ ha => ha.trans hy)))
    · have hx : x < m := hm x (by simp)
      exact h (u ++ [x]) v m y rfl
        (bad_mono (List.sublist_append_left _ _) (List.Sublist.refl _)
          (bad_raise hb (fun _ _ ha => ha.trans hx)))

private theorem avoid_insert_legal {s d : Bool} {l r : Word} {m : ℕ}
    (hm : ∀ a ∈ l ++ r, a < m) (h : Avoid s d (l ++ m :: r)) : legal s d l r := by
  rw [avoid_adjacent] at h
  cases d
  · induction l using List.reverseRecOn with
    | nil => trivial
    | append_singleton u y _ =>
      have hy : ¬ Bad s y m u r := h u r y m (by simp [List.append_assoc])
      have live : Live s u y r := fun hi hb =>
        hy (bad_raise hb fun a ha _ => hm a (by simp [ha]))
      simpa [legal, List.reverse_append] using live
  · cases r with
    | nil => trivial
    | cons y v =>
      have hy : ¬ Bad s y m l v := h l v m y rfl
      have live : Live s l y v := fun hi hb =>
        hy (bad_raise hb fun a ha _ => hm a (by simp [ha]))
      exact live

private theorem avoid_insert {s d : Bool} {l r : Word} {m : ℕ}
    (hm : ∀ a ∈ l ++ r, a < m) :
    Avoid s d (l ++ m :: r) ↔ Avoid s d (l ++ r) ∧ legal s d l r := by
  refine ⟨fun h => ⟨avoid_insert_old hm h, avoid_insert_legal hm h⟩, ?_⟩
  rintro ⟨hold, hlegal⟩ u v lo hi he hb
  have hl : ∀ a ∈ l, a < m := fun a ha => hm a (by simp [ha])
  have hr : ∀ a ∈ r, a < m := fun a ha => hm a (by simp [ha])
  have hmem : hi ∈ l ++ m :: r := by
    rw [he]
    cases d <;> simp
  have hle : hi ≤ m := by
    rcases List.mem_append.mp hmem with ha | ha
    · exact (hl hi ha).le
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.le_refl _
      · exact (hr hi ha).le
  have hlo : lo < m := (bad_lt hb).trans_le hle
  rcases lt_or_eq_of_le hle with hhi | hhi
  · -- Erasing the maximum recovers the occurrence with both adjacent letters intact.
    let keep : ℕ → Bool := fun a => decide (a < m)
    have hleft : l.filter keep = l := List.filter_eq_self.mpr
      (fun a ha => decide_eq_true (hl a ha))
    have hright : r.filter keep = r := List.filter_eq_self.mpr
      (fun a ha => decide_eq_true (hr a ha))
    have proj := congrArg (List.filter keep) he
    have hb' := bad_filter hle hb
    apply hold (u.filter keep) (v.filter keep) lo hi _ hb'
    cases d <;> simpa [List.filter_append, hleft, hright, show keep m = false by simp [keep],
      show keep lo = true from decide_eq_true hlo,
      show keep hi = true from decide_eq_true hhi] using proj
  · -- The low letter and both witnesses are smaller than the maximum.
    subst hi
    have hnl : m ∉ l := fun h => Nat.lt_irrefl _ (hl m h)
    have hnr : m ∉ r := fun h => Nat.lt_irrefl _ (hr m h)
    cases d
    · have he' : l ++ m :: r = (u ++ [lo]) ++ m :: v := by
        simpa [List.append_assoc] using he
      obtain ⟨he₁, _, he₂⟩ := (List.append_cons_inj_of_notMem hnl hnr).mp he'
      subst l
      subst r
      have live : Live s u lo v := by
        simpa [legal, List.reverse_append] using hlegal
      exact live m hb
    · have he' : l ++ m :: r = u ++ m :: lo :: v := he
      obtain ⟨hu, _, hv⟩ := (List.append_cons_inj_of_notMem hnl hnr).mp he'
      rw [hu, hv] at hlegal
      exact (show Live s u lo v from hlegal) m hb

private theorem mem_slots {l p : Word} {z : Word × Word}
    (h : z ∈ slots l p) : z.1 ++ z.2 = l ++ p := by
  induction p generalizing l with
  | nil =>
    have hz : z = (l, []) := List.mem_singleton.mp h
    subst z
    rfl
  | cons x p ih =>
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · simpa [List.append_assoc] using ih h

private theorem map_slots_insert (m : ℕ) (l p : Word) :
    ((slots l p).map fun z => z.1 ++ m :: z.2) =
      (List.permutations'Aux m p).map (l ++ ·) := by
  induction p generalizing l with
  | nil => simp [slots, List.permutations'Aux]
  | cons x p ih =>
    simp [slots, List.permutations'Aux, ih, List.map_map, Function.comp_def, List.append_assoc]

local notation "avoidingWords(" n ", " s ", " d ")" =>
  (List.filter (fun p => decide (Avoid s d p)) (List.permutations' (List.range n)))

local notation "legalSlots(" s ", " d ", " p ")" =>
  (List.filter (fun z => decide (legal s d (Prod.fst z) (Prod.snd z))) (slots [] p))

private theorem filter_insertions (s d : Bool) (m : ℕ) (p : Word)
    (hm : ∀ a ∈ p, a < m) :
    ((List.permutations'Aux m p).filter fun q => decide (Avoid s d q)) =
      if Avoid s d p then legalSlots(s, d, p).map (fun z => z.1 ++ m :: z.2) else [] := by
  have hinsert : ∀ z ∈ slots [] p,
      Avoid s d (z.1 ++ m :: z.2) ↔ Avoid s d p ∧ legal s d z.1 z.2 := by
    intro z hz
    have hp : z.1 ++ z.2 = p := by simpa using mem_slots hz
    simpa only [hp] using
      (avoid_insert (s := s) (d := d) (l := z.1) (r := z.2) (m := m) (hp.symm ▸ hm))
  have he : ((slots [] p).map fun z => z.1 ++ m :: z.2) = List.permutations'Aux m p := by
    simpa using map_slots_insert m [] p
  rw [← he, List.filter_map]
  by_cases hp : Avoid s d p
  · rw [ite_eq_left hp]
    congr 1
    apply List.filter_congr
    intro z hz
    simp [hinsert z hz, hp]
  · rw [ite_eq_right hp]
    suffices h : (slots [] p).filter ((fun q => decide (Avoid s d q)) ∘
        (fun z => z.1 ++ m :: z.2)) = [] by rw [h]; rfl
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    simp [hinsert z hz, hp]

private theorem flatMap_filter_left {α β : Type*} (p : α → Bool) (f : α → List β)
    (xs : List α) :
    (xs.filter p).flatMap f = xs.flatMap (fun x => if p x then f x else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]

private theorem avoidingWords_succ (n : ℕ) (s d : Bool) :
    avoidingWords(n + 1, s, d).Perm
      (avoidingWords(n, s, d).flatMap fun p =>
        legalSlots(s, d, p).map (fun z => z.1 ++ n :: z.2)) := by
  have hr : (List.range (n + 1)).Perm (n :: List.range n) := by
    rw [List.range_succ]
    simp
  refine (hr.permutations'.filter _).trans ?_
  rw [List.permutations', List.filter_flatMap, flatMap_filter_left]
  apply List.Perm.of_eq
  apply List.flatMap_congr
  intro p hp
  have hbound : ∀ a ∈ p, a < n := fun a ha =>
    List.mem_range.mp ((List.mem_permutations'.mp hp).subset ha)
  simpa using filter_insertions s d n p hbound

private theorem weighted_avoiding
    (scan_slots : ∀ (s d : Bool) (p : Word) (m : ℕ) (_hn : p.Nodup)
      (_hm : ∀ a ∈ p, a < m),
      (legalSlots(s, d, p).map fun z => scan s [] (z.1 ++ m :: z.2)) =
        bitNext s [] (scan s [] p))
    (n k : ℕ) (s d : Bool) :
    (avoidingWords(n, s, d).map fun p => bitRun s k (scan s [] p)).sum =
      bitRun s (n + k) [] := by
  induction n generalizing k with
  | zero =>
    have hnil : Avoid s d [] := by
      intro l r lo hi he
      cases d <;> simp at he
    simp [hnil, scan]
  | succ n ih =>
    have he := ((avoidingWords_succ n s d).map (fun p => bitRun s k (scan s [] p))).sum_nat
    rw [he, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    have hsteps : n.succ + k = n + (k + 1) :=
      (Nat.succ_add n k).trans (Nat.add_succ n k).symm
    rw [hsteps, ← ih (k + 1)]
    congr 1
    apply List.map_congr_left
    intro p hp
    have hperm : p.Perm (List.range n) :=
      List.mem_permutations'.mp (List.mem_filter.mp hp).1
    have hnd : p.Nodup := hperm.symm.nodup List.nodup_range
    have hbound : ∀ a ∈ p, a < n := fun a ha =>
      List.mem_range.mp (hperm.subset ha)
    change ((legalSlots(s, d, p).map fun z => z.1 ++ n :: z.2).map
      (fun q => bitRun s k (scan s [] q))).sum = bitRun s (k + 1) (scan s [] p)
    have hmap :
        (legalSlots(s, d, p).map fun z => z.1 ++ n :: z.2).map
          (fun q => bitRun s k (scan s [] q)) =
        (legalSlots(s, d, p).map fun z => scan s [] (z.1 ++ n :: z.2)).map
          (bitRun s k) := by simp [List.map_map, Function.comp_def]
    rw [hmap, scan_slots s d p n hnd hbound]
    rfl

private theorem reverse_permutations (n : ℕ) :
    ((List.range n).permutations.map List.reverse).Perm (List.range n).permutations := by
  have hn := List.nodup_permutations (List.range n) List.nodup_range
  apply (List.perm_ext_iff_of_nodup (hn.map List.reverse_injective) hn).mpr
  intro w
  rw [List.mem_map, List.mem_permutations]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (List.reverse_perm p).trans (List.mem_permutations.mp hp)
  · intro hp
    exact ⟨w.reverse, List.mem_permutations.mpr ((List.reverse_perm w).trans hp),
      List.reverse_reverse w⟩

theorem words_count (scan_slots : ∀ (s d : Bool) (p : Word) (m : ℕ) (_hn : p.Nodup)
    (_hm : ∀ a ∈ p, a < m),
    ((((slots [] p).filter fun z => decide (legal s d z.1 z.2)).map
      fun z => scan s [] (z.1 ++ m :: z.2))) = bitNext s [] (scan s [] p))
    (n : ℕ) (s d : Bool) : countAvoid n s d = bitRun s n [] := by
  have hperm : ((List.range n).permutations.map (fun p => if d then p.reverse else p)).Perm
      (List.range n).permutations' := by
    refine List.Perm.trans ?_ (List.permutations_perm_permutations' _)
    cases d
    · simp
    · exact reverse_permutations n
  have hlen := (hperm.filter (fun p => decide (Avoid s d p))).length_eq
  rw [List.filter_map, List.length_map] at hlen
  change countAvoid n s d = avoidingWords(n, s, d).length at hlen
  rw [hlen]
  simpa [bitRun] using weighted_avoiding scan_slots n 0 s d

end Lab
