module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic

/-! # Cyclic convolution by carry-free integer multiplication -/

@[expose] public section
namespace Lab

open scoped BigOperators

def pack (n B : ℕ) (a : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, a i * B ^ i

def digit (B x k : ℕ) : ℕ := x / B ^ k % B

def fastPack (B : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => fastPack B a t + a t * B ^ t

theorem pack_fast (n B : ℕ) (a : ℕ → ℕ) : pack n B a = fastPack B a n := by
  induction n with
  | zero => simp [pack, fastPack]
  | succ t ih => rw [pack, Finset.sum_range_succ, ← pack, ih, fastPack]

private theorem digit_sum {ι : Type*} (s : Finset ι) (c e : ι → ℕ) {B : ℕ} (k : ℕ)
    (hc : (∑ i ∈ s, c i) < B) :
    digit B (∑ i ∈ s, c i * B ^ e i) k = ∑ i ∈ s, if e i = k then c i else 0 := by
  let low := ∑ i ∈ s, if e i < k then c i * B ^ e i else 0
  let middle := ∑ i ∈ s, if e i = k then c i else 0
  let high := ∑ i ∈ s, if k < e i then c i * B ^ (e i - (k + 1)) else 0
  have hB : 0 < B := (Nat.zero_le _).trans_lt hc
  have hlow : low < B ^ k := by
    cases k with
    | zero => simp [low]
    | succ t =>
      calc
        low ≤ ∑ i ∈ s, c i * B ^ t := by
          apply Finset.sum_le_sum
          intro i _
          by_cases h : e i < t + 1
          · rw [ite_eq_left h]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (Nat.le_of_lt_succ h))
          · rw [ite_eq_right h]
            exact Nat.zero_le _
        _ < B ^ (t + 1) := by
          rw [← Finset.sum_mul, pow_succ']
          exact Nat.mul_lt_mul_of_pos_right hc (pow_pos hB t)
  have hmiddle : middle < B := by
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) hc
    intro i _
    split
    · exact le_rfl
    · exact Nat.zero_le _
  -- Factor the middle and upper terms by B ^ k.
  have hsplit : (∑ i ∈ s, c i * B ^ e i) = low + (middle + high * B) * B ^ k := by
    dsimp only [low, middle, high]
    simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (e i) k with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp only [ite_eq_right h.not_gt, ite_eq_right h.ne', ite_eq_left h, zero_mul, zero_add]
      have hexp : e i - (k + 1) + 1 + k = e i := by omega
      calc
        c i * B ^ e i = c i * B ^ (e i - (k + 1) + 1 + k) := by rw [hexp]
        _ = c i * B ^ (e i - (k + 1)) * B * B ^ k := by
          simp only [pow_add, pow_one, mul_assoc]
  change digit B (∑ i ∈ s, c i * B ^ e i) k = middle
  rw [hsplit, digit, Nat.add_mul_div_right _ _ (pow_pos hB k),
    Nat.div_eq_of_lt hlow, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmiddle]

private theorem pack_eq_sum_zmod {n : ℕ} [NeZero n] (B : ℕ) (a : ℕ → ℕ) :
    pack n B a = ∑ i : ZMod n, a i.val * B ^ i.val := by
  unfold pack
  symm
  refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.val_lt)
    ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _ j _ hij
    exact ZMod.val_injective n hij
  · intro i hi
    exact ⟨(i : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩

theorem convolution {n B M L : ℕ} [NeZero n] (a b : ℕ → ℕ)
    (ha : ∀ i < n, a i ≤ M) (hb : ∀ i < n, b i ≤ L)
    (hB : n * n * M * L < B) (k : ZMod n) :
    (∑ i : ZMod n, a i.val * b (k - i).val) =
    digit B (pack n B a * pack n B b) k.val +
    digit B (pack n B a * pack n B b) (k.val + n) := by
  let coefficient (p : ZMod n × ZMod n) := a p.1.val * b p.2.val
  let exponent (p : ZMod n × ZMod n) := p.1.val + p.2.val
  have hcoefficients : (∑ p, coefficient p) < B := by
    calc
      (∑ p, coefficient p) ≤ ∑ _ : ZMod n × ZMod n, M * L := by
        exact Finset.sum_le_sum fun p _ ↦ Nat.mul_le_mul (ha _ p.1.val_lt) (hb _ p.2.val_lt)
      _ = n * n * M * L := by
        rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_univ, Fintype.card_prod, ZMod.card]
        simp only [mul_assoc]
      _ < B := hB
  have hproduct : pack n B a * pack n B b = ∑ p, coefficient p * B ^ exponent p := by
    rw [pack_eq_sum_zmod, pack_eq_sum_zmod, Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [coefficient, exponent, pow_add]
    ac_rfl
  rw [hproduct, digit_sum Finset.univ coefficient exponent k.val hcoefficients,
    digit_sum Finset.univ coefficient exponent (k.val + n) hcoefficients,
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  symm
  apply Finset.sum_congr rfl
  intro i _
  -- The two exponents together select exactly the column k - i.
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single (k - i)]
  · by_cases hi : i.val ≤ k.val
    · have hexp : exponent (i, k - i) = k.val := by
        change i.val + (k - i).val = k.val
        rw [ZMod.val_sub hi, Nat.add_comm, Nat.sub_add_cancel hi]
      simp [hexp, coefficient, NeZero.ne n]
    · have hadd : i + (k - i) = k := by rw [add_comm, sub_add_cancel]
      have hwrap : n ≤ i.val + (k - i).val := by
        by_contra! h
        have hval := ZMod.val_add_of_lt h
        rw [hadd] at hval
        omega
      have hexp : exponent (i, k - i) = k.val + n := by
        change i.val + (k - i).val = k.val + n
        rw [ZMod.val_add_val_of_le hwrap, hadd]
      simp [hexp, coefficient, NeZero.ne n]
  · intro j _ hj
    have hne : i + j ≠ k := by
      intro hadd
      exact hj (eq_sub_iff_add_eq.mpr (by rwa [add_comm]))
    have hmod : exponent (i, j) % n ≠ k.val := by
      change (i.val + j.val) % n ≠ k.val
      rw [← ZMod.val_add]
      exact fun h ↦ hne (ZMod.val_injective n h)
    have hfirst : exponent (i, j) ≠ k.val := by
      intro h
      exact hmod (by rw [h, Nat.mod_eq_of_lt k.val_lt])
    have hsecond : exponent (i, j) ≠ k.val + n := by
      intro h
      exact hmod (by rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt k.val_lt])
    simp [hfirst, hsecond]
  · simp

end Lab
