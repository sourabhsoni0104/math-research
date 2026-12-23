import Lab.Sites

/-! # Updating the live record word at every legal insertion -/
namespace Lab
open scoped Classical

private theorem live_true_iff (l : Word) (y : ℕ) (r : Word) :
    Live true l y r ↔ ¬ ∃ a ∈ l, ∃ b ∈ r, y < b ∧ b < a := by
  constructor
  · rintro h ⟨a, ha, b, hb, hyb, hba⟩
    exact h (a + 1) ⟨a, ha, b, hb, hyb, hba, Nat.lt_succ_self a⟩
  · rintro h i ⟨a, ha, b, hb, hyb, hba, _⟩
    exact h ⟨a, ha, b, hb, hyb, hba⟩

private theorem live_false_iff (l : Word) (y : ℕ) (r : Word) :
    Live false l y r ↔
      ¬ ∃ (u v w : Word) (a b : ℕ), l = u ++ a :: v ++ b :: w ∧ y < b ∧ b < a := by
  constructor
  · rintro h ⟨u, v, w, a, b, he, hyb, hba⟩
    exact h (a + 1) ⟨u, v, w, a, b, he, hyb, hba, Nat.lt_succ_self a⟩
  · rintro h i ⟨u, v, w, a, b, he, hyb, hba, _⟩
    exact h ⟨u, v, w, a, b, he, hyb, hba⟩

private theorem isRec_iff (l : Word) (y : ℕ) :
    isRec l y = true ↔ ∀ a ∈ l, a < y := by
  simp [isRec, List.all_eq_true]

private theorem live_of_isRec {s : Bool} {l r : Word} {y : ℕ}
    (h : isRec l y = true) : Live s l y r := by
  have hlt := (isRec_iff l y).mp h
  cases s
  · rintro i ⟨u, v, w, a, b, he, hyb, hba, _⟩
    have ha : a ∈ l := by simp [he]
    exact (Nat.not_lt_of_ge (Nat.le_of_lt (hlt a ha))) (hyb.trans hba)
  · rw [live_true_iff]
    rintro ⟨a, ha, b, _, hyb, hba⟩
    exact (Nat.not_lt_of_ge (Nat.le_of_lt (hlt a ha))) (hyb.trans hba)

private theorem live_insert_right (s : Bool) (l q r : Word) (y m : ℕ)
    (hm : ∀ a ∈ l, a < m) :
    Live s l y (q ++ m :: r) ↔ Live s l y (q ++ r) := by
  cases s
  · rw [live_false_iff, live_false_iff]
  · rw [live_true_iff, live_true_iff]
    constructor
    · rintro h ⟨a, ha, b, hb, hyb, hba⟩
      exact h ⟨a, ha, b, List.mem_append.mpr ((List.mem_append.mp hb).imp_right
        (List.mem_cons_of_mem _)), hyb, hba⟩
    · rintro h ⟨a, ha, b, hb, hyb, hba⟩
      simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact h ⟨a, ha, b, List.mem_append_left _ hb, hyb, hba⟩
      · exact (Nat.not_lt_of_ge (Nat.le_of_lt (hm a ha))) hba
      · exact h ⟨a, ha, b, List.mem_append_right _ hb, hyb, hba⟩

private theorem live_false_cons (a y : ℕ) (l r : Word) :
    Live false (a :: l) y r ↔
      Live false l y r ∧ ∀ b ∈ l, y < b → a ≤ b := by
  rw [live_false_iff, live_false_iff]
  constructor
  · refine fun h => ⟨?_, ?_⟩
    · rintro ⟨u, v, w, c, b, he, hyb, hbc⟩
      exact h ⟨a :: u, v, w, c, b, congrArg (a :: ·) he, hyb, hbc⟩
    · intro b hb hyb
      by_contra hba
      obtain ⟨v, w, he⟩ := List.append_of_mem hb
      exact h ⟨[], v, w, a, b, congrArg (a :: ·) he, hyb, Nat.lt_of_not_ge hba⟩
  · rintro ⟨hl, ha⟩ ⟨u, v, w, c, b, he, hyb, hbc⟩
    cases u with
    | nil =>
      simp only [List.nil_append] at he
      obtain ⟨rfl, rfl⟩ := he
      have hb : b ∈ v ++ b :: w := by simp
      exact (Nat.not_lt_of_ge (ha b hb hyb)) hbc
    | cons x u =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact hl ⟨u, v, w, c, b, he.2, hyb, hbc⟩

private theorem live_false_insert_left (l q r : Word) (y m : ℕ)
    (hm : ∀ a ∈ l ++ q, a < m) :
    Live false (l ++ m :: q) y r ↔
      Live false (l ++ q) y r ∧ ∀ b ∈ q, ¬ y < b := by
  induction l with
  | nil =>
    simp only [List.nil_append] at hm ⊢
    rw [live_false_cons]
    exact and_congr_right fun _ => ⟨fun h b hb hyb => (Nat.not_le_of_lt (hm b hb)) (h b hb hyb),
      fun h b hb hyb => (h b hb hyb).elim⟩
  | cons a l ih =>
    simp only [List.cons_append] at hm ⊢
    rw [live_false_cons, live_false_cons, ih (fun b hb => hm b (List.mem_cons_of_mem _ hb))]
    have he : (∀ b ∈ l ++ m :: q, y < b → a ≤ b) ↔ (∀ b ∈ l ++ q, y < b → a ≤ b) := by
      simp only [List.mem_append, List.mem_cons]
      constructor
      · intro h b hb
        exact h b (hb.imp_right Or.inr)
      · intro h b hb
        rcases hb with hb | rfl | hb
        · exact h b (Or.inl hb)
        · exact fun _ => (hm a (List.mem_cons_self ..)).le
        · exact h b (Or.inr hb)
    rw [he]
    exact ⟨fun ⟨⟨h, hq⟩, ht⟩ => ⟨⟨h, ht⟩, hq⟩, fun ⟨⟨h, ht⟩, hq⟩ => ⟨⟨h, hq⟩, ht⟩⟩

private theorem live_true_insert_left (l q r : Word) (y m : ℕ)
    (hm : ∀ b ∈ r, b < m) :
    Live true (l ++ m :: q) y r ↔
      Live true (l ++ q) y r ∧ ∀ b ∈ r, ¬ y < b := by
  rw [live_true_iff, live_true_iff]
  constructor
  · refine fun h => ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, hyb, hba⟩
      exact h ⟨a, List.mem_append.mpr ((List.mem_append.mp ha).imp_right
        (List.mem_cons_of_mem _)), b, hb, hyb, hba⟩
    · exact fun b hb hyb => h ⟨m, List.mem_append_right _ (List.mem_cons_self ..),
        b, hb, hyb, hm b hb⟩
  · rintro ⟨h, hr⟩ ⟨a, ha, b, hb, hyb, hba⟩
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with ha | rfl | ha
    · exact h ⟨a, List.mem_append_left _ ha, b, hb, hyb, hba⟩
    · exact hr b hb hyb
    · exact h ⟨a, List.mem_append_right _ ha, b, hb, hyb, hba⟩

-- A suffix has a record exactly when some letter exceeds the entire prefix.
private theorem mem_scan_true (s : Bool) (l r : Word) :
    true ∈ scan s l r ↔ ∃ b ∈ r, isRec l b = true := by
  induction r generalizing l with
  | nil => simp [scan]
  | cons y r ih =>
    rw [scan, List.mem_append, ih]
    have hhead : (true ∈ (if Live s l y r then [isRec l y] else [])) ↔ isRec l y = true := by
      by_cases hy : isRec l y = true
      · simp [hy, live_of_isRec hy]
      · by_cases hl : Live s l y r <;> simp [hl, hy, eq_comm]
    rw [hhead]
    simp only [List.mem_cons, isRec_iff, List.mem_append, List.not_mem_nil, or_false]
    constructor
    · rintro (hy | ⟨b, hb, hlt⟩)
      · exact ⟨y, Or.inl rfl, hy⟩
      · exact ⟨b, Or.inr hb, fun a ha => hlt a (Or.inl ha)⟩
    · rintro ⟨b, rfl | hb, hlt⟩
      · exact Or.inl hlt
      · by_cases hy : ∀ a ∈ l, a < y
        · exact Or.inl hy
        · push Not at hy
          obtain ⟨a, ha, hya⟩ := hy
          refine Or.inr ⟨b, hb, ?_⟩
          rintro c (hc | rfl)
          · exact hlt c hc
          · exact hya.trans_lt (hlt a ha)

private theorem mem_scan_append_singleton (s : Bool) (l q : Word) (y : ℕ) :
    true ∈ scan s l (q ++ [y]) ↔ true ∈ scan s l q ∨ isRec (l ++ q) y = true := by
  simp only [mem_scan_true, List.mem_append, List.mem_singleton, isRec_iff]
  constructor
  · rintro ⟨b, hb | rfl, hlt⟩
    · exact Or.inl ⟨b, hb, hlt⟩
    · by_cases h : ∃ b ∈ q, ∀ a ∈ l, a < b
      · exact Or.inl h
      · refine Or.inr ?_
        rintro a (ha | ha)
        · exact hlt a ha
        · have hna : ¬ ∀ c ∈ l, c < a := fun hc => h ⟨a, ha, hc⟩
          push Not at hna
          obtain ⟨c, hc, hac⟩ := hna
          exact hac.trans_lt (hlt c hc)
  · rintro (⟨b, hb, hlt⟩ | hy)
    · exact ⟨b, Or.inl hb, hlt⟩
    · exact ⟨y, Or.inr rfl, fun a ha => hy a (Or.inl ha)⟩

-- A live letter survives before the first suffix record or as a record itself.
private theorem false_survives_iff (l q r : Word) (y : ℕ)
    (hn : ((l ++ q) ++ y :: r).Nodup) (hy : Live false (l ++ q) y r) :
    (∀ b ∈ q, ¬ y < b) ↔
      isRec (l ++ q) y = true ∨ true ∉ scan false l q := by
  have hyne : ∀ b ∈ l ++ q, b ≠ y :=
    fun b hb => (List.nodup_append.mp hn).2.2 b hb y (List.mem_cons_self ..)
  constructor
  · intro h
    by_cases hq : true ∈ scan false l q
    · obtain ⟨b, hb, hbr⟩ := (mem_scan_true false l q).mp hq
      have hby : b < y :=
        lt_of_le_of_ne (Nat.le_of_not_gt (h b hb)) (hyne b (List.mem_append_right _ hb))
      refine Or.inl ((isRec_iff _ _).mpr ?_)
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ((isRec_iff _ _).mp hbr a ha).trans hby
      · exact lt_of_le_of_ne (Nat.le_of_not_gt (h a ha)) (hyne a (List.mem_append_right _ ha))
    · exact Or.inr hq
  · rintro (h | h) b hb hyb
    · exact (Nat.not_lt_of_ge ((isRec_iff _ _).mp h b (List.mem_append_right _ hb)).le) hyb
    · have hbr : ¬ isRec l b = true := fun hbr => h ((mem_scan_true false l q).mpr ⟨b, hb, hbr⟩)
      rw [isRec_iff] at hbr
      push Not at hbr
      obtain ⟨a, ha, hba⟩ := hbr
      have hne := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2 a ha b hb
      obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
      obtain ⟨w, t, rfl⟩ := List.append_of_mem hb
      exact (live_false_iff _ _ _).mp hy
        ⟨u, v ++ w, t, a, b, by simp only [List.append_assoc, List.cons_append],
          hyb, lt_of_le_of_ne hba (Ne.symm hne)⟩

-- Among live letters, a later larger letter forces a later record.
private theorem true_survives_iff (p r : Word) (y : ℕ)
    (hn : (p ++ y :: r).Nodup) (hy : Live true p y r) :
    (∀ b ∈ r, ¬ y < b) ↔ true ∉ scan true (p ++ [y]) r := by
  rw [mem_scan_true]
  constructor
  · rintro h ⟨b, hb, hbr⟩
    exact h b hb ((isRec_iff _ _).mp hbr y (List.mem_append_right _ (by simp)))
  · intro h b hb hyb
    refine h ⟨b, hb, (isRec_iff _ _).mpr ?_⟩
    simp only [List.mem_append, List.mem_singleton]
    rintro a (ha | rfl)
    · have hne := (List.nodup_append.mp hn).2.2 a ha b (List.mem_cons_of_mem _ hb)
      have hab : ¬ b < a := fun hba => (live_true_iff _ _ _).mp hy ⟨a, ha, b, hb, hyb, hba⟩
      exact lt_of_le_of_ne (Nat.le_of_not_gt hab) hne
    · exact hyb

private theorem isRec_insert_left (l q : Word) {m y : ℕ} (h : y < m) :
    isRec (l ++ m :: q) y = false := by
  apply Bool.eq_false_iff.mpr
  intro hr
  exact (Nat.not_lt_of_ge h.le)
    ((isRec_iff _ _).mp hr m (List.mem_append_right _ (List.mem_cons_self ..)))

private theorem takeWhile_false_append (w : Bits) (b : Bool) :
    ((w ++ [b]).takeWhile (!·)).length =
      (w.takeWhile (!·)).length + (if true ∈ w ∨ b = true then 0 else 1) := by
  induction w with
  | nil => cases b <;> simp
  | cons a w ih =>
    cases a <;> simp [ih, Nat.add_right_comm]

private theorem gap_true_cons (b : Bool) (w : Bits) :
    gap true (b :: w) = gap true w + (if true ∈ w then 0 else 1) := by
  simp only [gap, ite_true, List.reverse_cons, takeWhile_false_append, List.mem_reverse]
  cases b <;> by_cases h : true ∈ w <;> simp [h]

private theorem gap_false_true (w : Bits) :
    gap false (true :: w) = w.count true + 1 := by
  simp [gap]

private theorem gap_false_false (w : Bits) :
    gap false (false :: w) = gap false w + 1 := by
  simp [gap, Nat.add_right_comm]

private theorem scan_suffix_true (l q r : Word) (m : ℕ)
    (hn : ((l ++ q) ++ r).Nodup) (hm : ∀ a ∈ (l ++ q) ++ r, a < m) :
    scan true (l ++ m :: q) r = List.replicate (gap true (scan true (l ++ q) r)) false := by
  induction r generalizing q with
  | nil => simp [scan, gap]
  | cons y r ih =>
    have hn' : ((l ++ (q ++ [y])) ++ r).Nodup := by
      simpa only [List.append_assoc, List.singleton_append] using hn
    have hm' : ∀ a ∈ (l ++ (q ++ [y])) ++ r, a < m := by
      simpa only [List.append_assoc, List.singleton_append] using hm
    have hy : y < m := hm y (List.mem_append_right _ (List.mem_cons_self ..))
    have hr : ∀ a ∈ r, a < m :=
      fun a ha => hm a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
    have ht := ih (q ++ [y]) hn' hm'
    simp only [← List.cons_append, ← List.append_assoc] at ht
    simp only [scan.eq_2, ht, isRec_insert_left l q hy, live_true_insert_left l q r y m hr]
    by_cases hl : Live true (l ++ q) y r
    · simp only [true_survives_iff _ _ _ hn hl]
      by_cases he : true ∈ scan true (l ++ (q ++ [y])) r <;>
        simp [hl, he, gap_true_cons, List.replicate_succ]
    · simp [hl]

private theorem scan_suffix_false (l q r : Word) (m : ℕ)
    (hn : ((l ++ q) ++ r).Nodup) (hm : ∀ a ∈ (l ++ q) ++ r, a < m) :
    scan false (l ++ m :: q) r =
      List.replicate (if true ∈ scan false l q then (scan false (l ++ q) r).count true
        else gap false (scan false (l ++ q) r)) false := by
  induction r generalizing q with
  | nil => simp [scan, gap]
  | cons y r ih =>
    have hn' : ((l ++ (q ++ [y])) ++ r).Nodup := by
      simpa only [List.append_assoc, List.singleton_append] using hn
    have hm' : ∀ a ∈ (l ++ (q ++ [y])) ++ r, a < m := by
      simpa only [List.append_assoc, List.singleton_append] using hm
    have hy : y < m := hm y (List.mem_append_right _ (List.mem_cons_self ..))
    have hp : ∀ a ∈ l ++ q, a < m := fun a ha => hm a (List.mem_append_left _ ha)
    have ht := ih (q ++ [y]) hn' hm'
    simp only [mem_scan_append_singleton, ← List.cons_append, ← List.append_assoc] at ht
    simp only [scan.eq_2, ht, isRec_insert_left l q hy, live_false_insert_left l q r y m hp]
    by_cases hl : Live false (l ++ q) y r
    · simp only [false_survives_iff l q r y hn hl]
      cases he : isRec (l ++ q) y <;> by_cases hq : true ∈ scan false l q <;>
        simp [hl, hq, gap_false_true, gap_false_false, List.replicate_succ]
    · have he : isRec (l ++ q) y ≠ true := fun h => hl (live_of_isRec h)
      simp [hl, he]

private theorem scan_at_max (s : Bool) (l r : Word) (m : ℕ)
    (hn : (l ++ r).Nodup) (hm : ∀ a ∈ l ++ r, a < m) :
    scan s l (m :: r) = true :: List.replicate (gap s (scan s l r)) false := by
  have hmrec : isRec l m = true :=
    (isRec_iff l m).mpr fun a ha => hm a (List.mem_append_left _ ha)
  simp only [scan.eq_2, live_of_isRec hmrec, ite_true, hmrec, List.singleton_append]
  cases s
  · have ht := scan_suffix_false l [] r m (by simpa using hn) (by simpa using hm)
    simpa [scan] using ht
  · have ht := scan_suffix_true l [] r m (by simpa using hn) (by simpa using hm)
    simpa using ht

private theorem bitNext_head_tail (s : Bool) (w v : Bits) :
    (w ++ true :: List.replicate (gap s v) false) :: (bitNext s w v).tail = bitNext s w v := by
  cases v <;> rfl

-- The prefix bits w are already fixed for every remaining cut.
-- In the after case, an illegal initial cut drops the head of bitNext.
private theorem scan_slots_aux (s d : Bool) (m : ℕ) (l r : Word) (w : Bits)
    (hn : (l ++ r).Nodup) (hm : ∀ a ∈ l ++ r, a < m)
    (hw : ∀ q t : Word, r = q ++ t →
      scan s [] ((l ++ q) ++ m :: t) = w ++ scan s l (q ++ m :: t)) :
    (((slots l r).filter fun z => decide (legal s d z.1 z.2)).map
      fun z => scan s [] (z.1 ++ m :: z.2)) =
      if d = true ∨ legal s false l r then bitNext s w (scan s l r)
      else (bitNext s w (scan s l r)).tail := by
  induction r generalizing l w with
  | nil =>
    have hcut := hw [] [] rfl
    simp only [List.append_nil, List.nil_append, scan_at_max s l [] m hn hm] at hcut
    have hbefore : legal s true l [] := trivial
    cases d <;> by_cases h : legal s false l [] <;>
      simp [slots, scan.eq_1, bitNext.eq_1, h, hbefore, hcut]
  | cons y r ih =>
    have hcut := hw [] (y :: r) rfl
    simp only [List.append_nil, List.nil_append, scan_at_max s l (y :: r) m hn hm] at hcut
    have hn' : ((l ++ [y]) ++ r).Nodup := by
      simpa only [List.append_assoc, List.singleton_append] using hn
    have hm' : ∀ a ∈ (l ++ [y]) ++ r, a < m := by
      simpa only [List.append_assoc, List.singleton_append] using hm
    have hp : ∀ a ∈ l, a < m := fun a ha => hm a (List.mem_append_left _ ha)
    have hw' : ∀ q t : Word, r = q ++ t →
        scan s [] (((l ++ [y]) ++ q) ++ m :: t) =
          (w ++ (if Live s l y r then [isRec l y] else [])) ++
            scan s (l ++ [y]) (q ++ m :: t) := by
      intro q t h
      have he := hw (y :: q) t (congrArg (y :: ·) h)
      rw [List.append_cons l y q, List.cons_append, scan.eq_2 s l,
        live_insert_right s l q t y m hp, ← h, ← List.append_assoc] at he
      exact he
    have htail := ih (l ++ [y]) (w ++ (if Live s l y r then [isRec l y] else [])) hn' hm' hw'
    have hbefore : legal s true l (y :: r) ↔ Live s l y r := Iff.rfl
    have hafter : legal s false (l ++ [y]) r ↔ Live s l y r := by
      simp [legal, List.reverse_append]
    cases d <;> by_cases h : legal s false l (y :: r) <;> by_cases hl : Live s l y r <;>
      simp [slots, htail, hcut, hbefore, hafter, h, hl, scan.eq_2, bitNext.eq_2,
        bitNext_head_tail]

theorem scan_slots (s d : Bool) (p : Word) (m : ℕ) (hn : p.Nodup)
    (hm : ∀ a ∈ p, a < m) :
    ((((slots [] p).filter fun z => decide (legal s d z.1 z.2)).map
      fun z => scan s [] (z.1 ++ m :: z.2))) = bitNext s [] (scan s [] p) := by
  simpa [legal] using
    scan_slots_aux s d m [] p [] hn hm (fun _ _ _ => rfl)

end Lab
