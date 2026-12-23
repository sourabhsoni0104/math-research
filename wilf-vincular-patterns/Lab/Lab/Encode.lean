import Lab.Walk
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Encode record indicators as a stack of lengths of runs of zeros -/
namespace Lab

private def pre (w : Bits) (t : Word) := if t = [] then [] else w ++ [true]

def decode : Word → Bits
  | [] => []
  | a :: w => pre (decode w) w ++ List.replicate a false

private lemma zeros (a : ℕ) : List.replicate (a+1) false =
    List.replicate a false ++ [false] := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.replicate_succ]; conv => rhs; rw [List.replicate_succ]
                 rw [ih]; rfl

private lemma zero_count (a : ℕ) : (List.replicate a false).count true = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ, ih]

private def fits (r : Bits) (top k : ℕ) : Prop :=
  r.count true = k ∧ (k = 0 → r = []) ∧
  (k ≠ 0 → ∃ t, r = true :: t) ∧
  (k ≠ 0 → ∃ u, r.reverse = List.replicate top false ++ true :: u)

private lemma fits_more {r : Bits} {top k : ℕ} (hr : fits r top k)
    (a : ℕ) (ha : k = 0 → top = a) :
    fits (true :: (List.replicate a false ++ r)) top (k+1) := by
  refine ⟨by simp [zero_count, hr.1], by simp, fun _ => ⟨_, rfl⟩, ?_⟩
  intro _
  by_cases h : k = 0
  · exact ⟨[], by simp [hr.2.1 h, ha h]⟩
  obtain ⟨u, hu⟩ := hr.2.2.2 h
  exact ⟨u ++ List.replicate a false ++ [true], by simp [hu]⟩

private lemma gap_rule {r : Bits} {top k : ℕ} (hr : fits r top k) (s : Bool) (a : ℕ) :
    gap s (List.replicate a false ++ r) =
      (if s && k != 0 then top+1 else a+k) := by
  by_cases h : k = 0
  · rw [hr.2.1 h, h]
    cases s <;> simp [gap, zero_count]
  obtain ⟨t, ht⟩ := hr.2.2.1 h
  obtain ⟨u, hu⟩ := hr.2.2.2 h
  cases s
  · simp [gap, ht, zero_count]
    simpa [ht] using hr.1
  · have e : true ∈ r := by simp [ht]
    simp [gap, h, hu, e]

private def later (s : Bool) (l : Bits) : Bits → List Bits
  | [] => []
  | y::t => bitNext s (l ++ [y]) t

private lemma zeros_next {r : Bits} {top k : ℕ} (hr : fits r top k) (s : Bool)
    (l : Bits) (a : ℕ) :
    bitNext s l (List.replicate a false ++ r) =
      ((List.range (a+1)).map fun b =>
        (l ++ List.replicate (a-b) false) ++ true ::
          List.replicate (if s && k != 0 then top+1 else b+k) false).reverse ++
      later s (l ++ List.replicate a false) r := by
  induction a generalizing l with
  | zero =>
    have hg := gap_rule hr s 0
    cases r <;> simp [bitNext.eq_1, bitNext.eq_2, later, List.range_succ] <;>
      simpa using hg
  | succ a ih =>
    have hg := gap_rule hr s (a+1)
    rw [List.replicate_succ, List.cons_append] at hg
    rw [List.replicate_succ, List.cons_append, bitNext.eq_2, hg]
    rw [ih, @List.range_succ (a+1), List.map_append, List.reverse_append]
    simp only [List.map_singleton, List.reverse_singleton, List.nil_append,
      Nat.sub_self, List.replicate_zero, List.cons_append,
      List.append_assoc]
    congr 3
    apply List.map_congr_left
    intro b hb
    have h := List.mem_range.mp hb
    rw [show a+1-b = a-b+1 by omega, List.replicate_succ]
    simp

private lemma cuts_bits {r : Bits} {top k : ℕ} (hr : fits r top k)
    (s : Bool) (w : Word) (hw : w ≠ []) (ha : k = 0 → top = w.headD 0) :
    bitNext s [] (decode w ++ r) =
      ((cuts s top k w).map decode).reverse ++ later s (decode w) r := by
  induction w generalizing r k with
  | nil => contradiction
  | cons a t ih =>
    have hg := zeros_next hr s (pre (decode t) t) a
    rw [cuts, List.map_append, List.reverse_append, List.map_map, List.append_assoc]
    have aux : (((List.range (a+1)).map (decode ∘ fun b =>
        (if s && k != 0 then top+1 else b+k) :: (a-b) :: t))).reverse ++
        later s (decode (a::t)) r =
        bitNext s (pre (decode t) t) (List.replicate a false ++ r) := by
      rw [hg]
      simp only [Function.comp_def, decode, pre, List.cons_ne_nil, ↓reduceIte,
        List.append_assoc, List.singleton_append]
    rw [aux]
    by_cases ht : t = []
    · subst t
      simp [decode, pre, cuts]
    have e := ih (fits_more hr a ha) ht (by simp)
    rw [decode, pre, ite_eq_right ht]
    simpa only [later, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append] using e

theorem bitRun_walk (s : Bool) (n : ℕ) (w : Word) (hw : w ≠ []) :
    (bitRun s n (decode w) : ℤ) = walk s n w (fun _ => 1) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have he := cuts_bits (r := []) (top := w.headD 0) (k := 0)
      (by simp [fits]) s w hw (by simp)
    simp only [later, List.append_nil] at he
    rw [bitRun, he, List.map_reverse, List.sum_reverse, List.map_map, walk, grow]
    have hn : ∀ (k : ℕ) (v : Word), [] ∉ cuts s (w.headD 0) k v := by
      intro k v
      induction v generalizing k with
      | nil => simp [cuts]
      | cons a t t_ih => rw [cuts, List.mem_append, not_or]; exact ⟨by simp, t_ih _⟩
    rw [Nat.cast_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    exact ih x (fun h => hn 0 w (h ▸ hx))

end Lab
