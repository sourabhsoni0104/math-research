import Lab.Walk

/-! # Decomposition of histories at their last bottom visit -/
namespace Lab

/-- The new top in a cut at the reserve, after popping the upper stack `u`. -/
private def bottomTop (s : Bool) (u : Word) (b : ℕ) : ℕ :=
  if s && u.length != 0 then u.headD 0 + 1 else b + u.length

/-- Evaluate the upper stack when the reserve is zero. -/
private def atZero (g : Word → ℤ) (w : Word) : ℤ :=
  if base w = 0 then g w.dropLast else 0

@[simp] private theorem base_append_singleton (u : Word) (a : ℕ) :
    base (u ++ [a]) = a := by
  simp [base]

@[simp] private theorem ht_append_singleton (u : Word) (a : ℕ) :
    ht (u ++ [a]) = u.length := by
  simp [ht]

private theorem dropLast_append_base {w : Word} (h : w ≠ []) :
    w.dropLast ++ [base w] = w := by
  simpa [base, List.getLast?_eq_some_getLast h] using List.dropLast_append_getLast h

private theorem headD_append_singleton {u : Word} (h : u ≠ []) (a : ℕ) :
    (u ++ [a]).headD 0 = u.headD 0 := by
  cases u with
  | nil => contradiction
  | cons x u => rfl

private theorem rootVal_append_singleton (s : Bool) (u : Word) (a : ℕ) :
    rootVal s (u ++ [a]) = bottomTop s u a := by
  simp only [rootVal, ht_append_singleton, base_append_singleton, bottomTop]
  cases u <;> simp

@[simp] private theorem atZero_append_singleton (g : Word → ℤ) (u : Word) (a : ℕ) :
    atZero g (u ++ [a]) = if a = 0 then g u else 0 := by
  simp [atZero]

private theorem cuts_append_singleton (s : Bool) (top k : ℕ) (u : Word) (a : ℕ) :
    cuts s top k (u ++ [a]) =
      (cuts s top k u).map (fun v => v ++ [a]) ++
      cuts s top (k + u.length) [a] := by
  induction u generalizing k with
  | nil => simp [cuts]
  | cons x u ih =>
      simp only [List.cons_append, cuts, List.map_append, List.map_map,
        List.length_cons, ih, List.append_assoc]
      rw [show k + (u.length + 1) = k + 1 + u.length by omega]
      rfl

private theorem grow_append_singleton (s : Bool) (u : Word) (a : ℕ) :
    grow s (u ++ [a]) =
      (grow s u).map (fun v => v ++ [a]) ++
      (List.range (a + 1)).map (fun b => [bottomTop s u b, a - b]) := by
  cases u with
  | nil => simp [grow, cuts, bottomTop]
  | cons x u =>
      change cuts s x 0 ((x :: u) ++ [a]) = _
      rw [cuts_append_singleton]
      simp [grow, cuts, bottomTop]

private theorem grow_length {s : Bool} {w x : Word} (h : x ∈ grow s w) :
    2 ≤ x.length := by
  have cuts_length : ∀ (v : Word) (top k : ℕ), x ∈ cuts s top k v → 2 ≤ x.length := by
    intro v
    induction v with
    | nil => simp [cuts]
    | cons a v ih =>
        intro top k hx
        simp only [cuts, List.mem_append, List.mem_map] at hx
        rcases hx with ⟨b, _, rfl⟩ | hx
        · simp
        · exact ih top (k + 1) hx
  exact cuts_length w _ _ h

private theorem walk_add (s : Bool) (n : ℕ) (w : Word) (f g : Word → ℤ) :
    walk s n w (fun x => f x + g x) = walk s n w f + walk s n w g := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [walk, ih, List.sum_map_add]

private theorem walk_zero_weight (s : Bool) (n : ℕ) (w : Word) :
    walk s n w (fun _ => 0) = 0 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [walk, ih, List.sum_map_zero]

private theorem walk_congr_length (s : Bool) (n : ℕ) (w : Word) {d : ℕ}
    (hd : d ≤ 2) (hw : d ≤ w.length) {f g : Word → ℤ}
    (h : ∀ x : Word, d ≤ x.length → f x = g x) :
    walk s n w f = walk s n w g := by
  induction n generalizing w with
  | zero => exact h w hw
  | succ n ih =>
      simp only [walk]
      congr 1
      exact List.map_congr_left fun x hx => ih x (hd.trans (grow_length hx))

private theorem walk_succ_congr_long (s : Bool) (n : ℕ) (w : Word)
    {f g : Word → ℤ} (h : ∀ x : Word, 2 ≤ x.length → f x = g x) :
    walk s (n + 1) w f = walk s (n + 1) w g := by
  simp only [walk]
  congr 1
  exact List.map_congr_left fun x hx => walk_congr_length s n x le_rfl (grow_length hx) h

private theorem walk_append_singleton (s : Bool) (n : ℕ) (u : Word) (a : ℕ)
    (f : Word → ℤ) :
    walk s (n + 1) (u ++ [a]) f =
      ((grow s u).map fun v => walk s n (v ++ [a]) f).sum +
      ((List.range (a + 1)).map
        fun b => walk s n [bottomTop s u b, a - b] f).sum := by
  simp only [walk, grow_append_singleton, List.map_append, List.sum_append, List.map_map]
  rfl

private theorem walk_congr_zero_reserve (s : Bool) (n : ℕ) (u : Word)
    {f g : Word → ℤ} (h : ∀ v : Word, f (v ++ [0]) = g (v ++ [0])) :
    walk s n (u ++ [0]) f = walk s n (u ++ [0]) g := by
  induction n generalizing u with
  | zero => exact h u
  | succ n ih =>
      rw [walk_append_singleton, walk_append_singleton]
      simp only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil, Nat.zero_sub,
        List.sum_cons, List.sum_nil, add_zero]
      congr 1
      · congr 1
        exact List.map_congr_left fun v _ => ih v
      · exact ih [bottomTop s u 0]

/-- Decrease the initial reserve by one, accounting for the walks with positive
terminal reserve by decreasing that reserve by one as well. -/
private theorem walk_shift_reserve (s : Bool) (n : ℕ) (u : Word) (a : ℕ) (g : Word → ℤ) :
    walk s n (u ++ [a + 1])
      (fun w => if base w = 0 then 0 else g (w.dropLast ++ [base w - 1])) =
      walk s n (u ++ [a]) g := by
  let f : Word → ℤ := fun w => if base w = 0 then 0 else g (w.dropLast ++ [base w - 1])
  change walk s n (u ++ [a + 1]) f = walk s n (u ++ [a]) g
  induction n generalizing u a with
  | zero => simp [walk, f]
  | succ n ih =>
      rw [walk_append_singleton, walk_append_singleton, List.sum_range_succ]
      have zeroTerm : walk s n [bottomTop s u (a + 1), a + 1 - (a + 1)] f = 0 := by
        rw [Nat.sub_self]
        calc
          walk s n ([bottomTop s u (a + 1)] ++ [0]) f =
              walk s n ([bottomTop s u (a + 1)] ++ [0]) (fun _ => 0) :=
            walk_congr_zero_reserve s n _ (fun v => by simp [f])
          _ = 0 := walk_zero_weight s n _
      rw [zeroTerm, add_zero]
      congr 1
      · congr 1
        exact List.map_congr_left fun v _ => ih v a
      · congr 1
        apply List.map_congr_left
        intro b hb
        have hba : b ≤ a := by simpa using List.mem_range.mp hb
        have hsub : a + 1 - b = a - b + 1 := by omega
        rw [hsub]
        exact ih [bottomTop s u b] (a - b)

private theorem walk_sum_reserves (s : Bool) (n : ℕ) (u : Word) (a : ℕ) (g : Word → ℤ) :
    walk s n (u ++ [a]) (fun w => g w.dropLast) =
      ∑ c ∈ Finset.range (a + 1), walk s n (u ++ [c]) (atZero g) := by
  let f : Word → ℤ := fun w => g w.dropLast
  change walk s n (u ++ [a]) f = _
  induction a with
  | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      exact walk_congr_zero_reserve s n u (fun v => by simp [f])
  | succ a ih =>
      let pos : Word → ℤ := fun w => if base w = 0 then 0 else f w
      have hf : f = fun w => pos w + atZero g w := by
        funext w
        by_cases h : base w = 0 <;> simp [f, pos, atZero, h]
      have hpos : walk s n (u ++ [a + 1]) pos = walk s n (u ++ [a]) f := by
        simpa only [pos, f, List.dropLast_concat] using walk_shift_reserve s n u a f
      nth_rw 1 [hf]
      rw [walk_add, hpos, ih]
      exact (Finset.sum_range_succ _ (a + 1)).symm

private theorem walk_one_atZero (s : Bool) (u : Word) (a : ℕ) (g : Word → ℤ) :
    walk s 1 (u ++ [a]) (atZero g) =
      (if a = 0 then walk s 1 u g else 0) + g [rootVal s (u ++ [a])] := by
  rw [walk_append_singleton]
  simp only [walk, atZero_append_singleton]
  have upper :
      ((grow s u).map fun v => if a = 0 then g v else 0).sum =
        if a = 0 then ((grow s u).map g).sum else 0 := by
    by_cases ha : a = 0 <;> simp [ha]
  rw [upper]
  congr 1
  change ((List.range (a + 1)).map
    fun b => if a - b = 0 then g [bottomTop s u b] else 0).sum = _
  rw [List.sum_range_succ]
  simp only [Nat.sub_self, ite_true, rootVal_append_singleton]
  have hzero : ((List.range a).map
      fun b => if a - b = 0 then g [bottomTop s u b] else 0).sum = 0 := by
    rw [List.map_congr_left (g := fun _ => 0)]
    · exact List.sum_map_zero
    · intro b hb
      have hba := List.mem_range.mp hb
      have hsub : a - b ≠ 0 := by omega
      simp [hsub]
  rw [hzero, zero_add]

private theorem sum_map_finset_sum (l : List Word) (r : Finset ℕ) (f : Word → ℕ → ℤ) :
    (l.map fun x => ∑ j ∈ r, f x j).sum = ∑ j ∈ r, (l.map fun x => f x j).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- The first term counts walks that never touch the reserve. In each summand,
the walk up to the last touch is followed by a walk above the new reserve zero. -/
private theorem walk_last_touch (s : Bool) (n : ℕ) (u : Word) (a : ℕ) (g : Word → ℤ) :
    walk s n (u ++ [a]) (atZero g) =
      (if a = 0 then walk s n u g else 0) +
      ∑ j ∈ Finset.range n, walk s j (u ++ [a]) (fun w =>
        walk s (n - (j + 1)) [rootVal s w] g) := by
  induction n generalizing u a with
  | zero => simp [walk]
  | succ n ih =>
      have expand (x : Word) (hx : x ≠ []) :
          walk s n x (atZero g) =
            atZero (fun v => walk s n v g) x +
              ∑ j ∈ Finset.range n, walk s j x (fun w =>
                walk s (n - (j + 1)) [rootVal s w] g) := by
        rw [← dropLast_append_base hx, ih, atZero_append_singleton]
      change ((grow s (u ++ [a])).map fun x => walk s n x (atZero g)).sum = _
      rw [List.map_congr_left (fun x hx => expand x fun hn => by
        simpa [hn] using grow_length hx), List.sum_map_add, sum_map_finset_sum]
      change walk s 1 (u ++ [a]) (atZero (fun v => walk s n v g)) +
        (∑ j ∈ Finset.range n, walk s (j + 1) (u ++ [a]) (fun w =>
          walk s (n - (j + 1)) [rootVal s w] g)) = _
      rw [walk_one_atZero, Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.add_sub_cancel, walk]
      ac_rfl

private theorem singleton_last_touch (s : Bool) (n i : ℕ) (g : Word → ℤ) :
    walk s (n + 1) [i] (atZero g) =
      ∑ j ∈ Finset.range (n + 1), kv s j i (fun k => walk s (n - j) [k] g) := by
  have empty : walk s (n + 1) [] g = 0 := rfl
  simpa only [List.nil_append, empty, ite_self, zero_add, Nat.add_sub_add_right, kv] using
    walk_last_touch s (n + 1) [] i g

private theorem aw_eq_atZero (f : ℕ → ℤ) :
    aw f = atZero (fun u => f u.length) := by
  funext w
  simp [aw, atZero, ht, List.length_dropLast]

private def upperHead (f : ℕ → ℤ) (w : Word) : ℤ :=
  if w = [] then 0 else f (w.headD 0)

private theorem upperHead_dropLast (f : ℕ → ℤ) (w : Word) :
    upperHead f w.dropLast = if ht w = 0 then 0 else f (w.headD 0) := by
  induction w using List.reverseRecOn with
  | nil => simp [upperHead, ht]
  | append_singleton u a ih =>
      rw [List.dropLast_concat, ht_append_singleton]
      by_cases hu : u = []
      · simp [hu, upperHead]
      · have hlen : u.length ≠ 0 := by simpa using hu
        rw [headD_append_singleton hu]
        simp [upperHead, hu, hlen]

private theorem qw_eq_atZero (f : ℕ → ℤ) : qw f = atZero (upperHead f) := by
  funext w
  by_cases h : base w = 0 <;> simp [qw, atZero, upperHead_dropLast, h]

private theorem walk_height_sum (s : Bool) (m k : ℕ) (f : ℕ → ℤ) :
    walk s m [k] (fun w => f w.length) =
      ∑ c ∈ Finset.range (k + 1), av s m c (fun a => f (a + 1)) := by
  calc
    walk s m [k] (fun w => f w.length) =
        walk s m [k] (fun w => f (w.dropLast.length + 1)) := by
      apply walk_congr_length s m [k] (d := 1) (by decide) (by simp)
      intro w hw
      rw [List.length_dropLast, Nat.sub_add_cancel hw]
    _ = ∑ c ∈ Finset.range (k + 1), av s m c (fun a => f (a + 1)) := by
      simpa only [List.nil_append, av, aw_eq_atZero] using
        walk_sum_reserves s m [] k (fun u => f (u.length + 1))

private theorem walk_head_sum (s : Bool) (m k : ℕ) (f : ℕ → ℤ) :
    walk s (m + 1) [k] (upperHead f) =
      ∑ c ∈ Finset.range (k + 1), qv s (m + 1) c f := by
  calc
    walk s (m + 1) [k] (upperHead f) =
        walk s (m + 1) [k] (fun w => upperHead f w.dropLast) := by
      apply walk_succ_congr_long
      intro w hw
      have hne : w ≠ [] := List.length_pos_iff.mp (by omega)
      have hht : ht w ≠ 0 := by unfold ht; omega
      rw [upperHead_dropLast]
      simp [upperHead, hne, hht]
    _ = ∑ c ∈ Finset.range (k + 1), qv s (m + 1) c f := by
      simpa only [List.nil_append, qv, qw_eq_atZero] using
        walk_sum_reserves s (m + 1) [] k (upperHead f)

theorem av_step (s : Bool) (n i : ℕ) (f : ℕ → ℤ) :
    av s (n+1) i f =
    ∑ j ∈ Finset.range (n+1), kv s j i (fun k =>
      ∑ c ∈ Finset.range (k+1), av s (n-j) c (fun a => f (a+1))) := by
  rw [av, aw_eq_atZero, singleton_last_touch]
  simp only [walk_height_sum]

private theorem qv_length_zero (s : Bool) (i : ℕ) (f : ℕ → ℤ) : qv s 0 i f = 0 := by
  simp [qv, walk, qw, ht]

theorem qv_step (s : Bool) (n i : ℕ) (f : ℕ → ℤ) :
    qv s (n+1) i f = kv s n i f +
    ∑ j ∈ Finset.range (n+1), kv s j i (fun k =>
      ∑ c ∈ Finset.range (k+1), qv s (n-j) c f) := by
  rw [qv, qw_eq_atZero, singleton_last_touch]
  rw [Finset.sum_range_succ (fun j => kv s j i (fun k => walk s (n - j) [k] (upperHead f))) n,
    Finset.sum_range_succ (fun j => kv s j i (fun k =>
      ∑ c ∈ Finset.range (k + 1), qv s (n - j) c f)) n]
  have prefixSum :
      (∑ j ∈ Finset.range n, kv s j i (fun k => walk s (n - j) [k] (upperHead f))) =
      ∑ j ∈ Finset.range n, kv s j i (fun k =>
        ∑ c ∈ Finset.range (k + 1), qv s (n - j) c f) := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := by
      have hjn := Finset.mem_range.mp hj
      exact ⟨n - j - 1, by omega⟩
    simp only [hm, walk_head_sum]
  simp only [prefixSum, Nat.sub_self, walk, upperHead, List.cons_ne_nil, ite_false,
    List.headD_cons, qv_length_zero, Finset.sum_const_zero]
  change _ = kv s n i f + (_ + walk s n [i] (fun _ => 0))
  rw [walk_zero_weight, add_zero, add_comm]

private theorem rootVal_false_eq (w : Word) :
    rootVal false w = base w + w.dropLast.length := by
  simp [rootVal, ht, List.length_dropLast]

theorem kv_false_succ (n i : ℕ) (f : ℕ → ℤ) :
    kv false n (i+1) f = av false n (i+1) f + kv false n i (fun a => f (a+1)) := by
  have split : (fun w => f (rootVal false w)) =
      fun w => aw f w + (if base w = 0 then 0 else f (rootVal false w)) := by
    funext w
    by_cases h : base w = 0 <;> simp [aw, rootVal, h]
  unfold kv av
  nth_rw 1 [split]
  rw [walk_add]
  congr 1
  have shifted :
      (fun w => if base w = 0 then 0 else
        f (rootVal false (w.dropLast ++ [base w - 1]) + 1)) =
      (fun w => if base w = 0 then 0 else f (rootVal false w)) := by
    funext w
    by_cases h : base w = 0
    · simp [h]
    · simp only [h, ite_false, rootVal_false_eq, List.dropLast_concat, base_append_singleton]
      congr 1
      omega
  simpa only [List.nil_append, shifted] using
    walk_shift_reserve false n [] i (fun w => f (rootVal false w + 1))

theorem kv_zero_base (n : ℕ) (f : ℕ → ℤ) : kv false n 0 f = av false n 0 f := by
  exact walk_congr_zero_reserve false n [] (fun v => by simp [rootVal_false_eq, aw])

theorem kv_true_succ (n i : ℕ) (f : ℕ → ℤ) :
    kv true (n+1) i f =
      ∑ c ∈ Finset.range (i+1), qv true (n+1) c (fun a => f (a+1)) := by
  calc
    kv true (n+1) i f = walk true (n+1) [i] (upperHead (fun a => f (a+1))) := by
      unfold kv
      apply walk_succ_congr_long
      intro w hw
      have hne : w ≠ [] := List.length_pos_iff.mp (by omega)
      have hht : ht w ≠ 0 := by unfold ht; omega
      simp [rootVal, upperHead, hne, hht]
    _ = _ := walk_head_sum true n i (fun a => f (a + 1))

end Lab
