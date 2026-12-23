import Lab.Series
import Lab.Complement
import Lab.Scan
import Lab.Words
import Lab.Encode
import Lab.Decompose

/-! # The four Wilf-equivalent vincular patterns of Beaton and Britt -/
namespace Lab
open PowerSeries

private lemma apply_product (B D : FPS) (n i : ℕ) (f : Vec) :
    coeff n (B*L*D) f i =
      ∑ j ∈ Finset.range (n+1), coeff j B
        (fun k => ∑ c ∈ Finset.range (k+1), coeff (n-j) D f c) i := by
  rw [coeff_mul, LinearMap.sum_apply, Finset.sum_apply]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => (coeff j (B*L) * coeff k D) f i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [L, coeff_mul_C]
  rfl

private lemma eqA (s : Bool) : A s = 1-S*U + X*(K s*L*A s*U) := by
  apply PowerSeries.ext
  intro n
  rw [map_add, map_sub, S, U, coeff_mul_C, coeff_C]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, add_zero, coeff_zero_one, ite_eq_left rfl]
    ext f i
    rw [coeffA]
    cases i <;> simp [av, walk, aw, base, ht, down, up]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_mul_C, coeff_one, ite_eq_right (Nat.succ_ne_zero n),
      ite_eq_right (Nat.succ_ne_zero n), zero_mul, sub_zero, zero_add]
    ext f i
    rw [coeffA, av_step]
    change _ = coeff n (K s*L*A s) (up f) i
    rw [apply_product]
    simp only [coeffK, coeffA]
    rfl

private lemma eqK : K false = A false + S*K false*U := by
  apply PowerSeries.ext
  intro n
  rw [map_add, U, S, coeff_mul_C, coeff_C_mul]
  ext f i
  rw [coeffK, LinearMap.add_apply, Pi.add_apply, coeffA]
  cases i with
  | zero =>
    change _ = _ + (0 : ℤ)
    rw [add_zero, kv_zero_base]
  | succ i =>
    change _ = _ + coeff n (K false) (up f) i
    rw [coeffK, kv_false_succ]
    rfl

private lemma eqK' : K true = 1 + L*Q true*U := by
  apply PowerSeries.ext
  intro n
  rw [map_add, L, U, coeff_mul_C, coeff_C_mul, coeff_one]
  ext f i
  rw [coeffK, LinearMap.add_apply, Pi.add_apply]
  change _ = _ + ∑ c ∈ Finset.range (i+1), coeff n (Q true) (up f) c
  simp only [coeffQ]
  cases n with
  | zero =>
    simp [kv, walk, rootVal, ht, base, qv, qw]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), LinearMap.zero_apply, Pi.zero_apply, zero_add,
      kv_true_succ]
    rfl

private lemma eqQ : Q true = X*(K true + K true*L*Q true) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul]
    ext f i
    rw [coeffQ]
    simp [qv, walk, qw, ht]
  | succ n =>
    rw [coeff_succ_X_mul, map_add]
    ext f i
    rw [coeffQ, qv_step, LinearMap.add_apply, Pi.add_apply, coeffK, apply_product]
    simp only [coeffK, coeffQ]

theorem stack_identity : K false = K true :=
  series_equal eqA eqK eqK' eqQ

private lemma counted (n : ℕ) (s d : Bool) :
    (countAvoid n s d : ℤ) = coeff n (K s) (fun _ => 1) 0 := by
  rw [words_count scan_slots, coeffK]
  exact bitRun_walk s n [0] (by simp)

theorem main_theorem : Conjecture := by
  intro n
  have same (s d : Bool) : countAvoid n s d = countAvoid n true true := by
    apply Nat.cast_injective (R := ℤ)
    rw [counted, counted]
    cases s
    · rw [stack_identity]
    · rfl
  exact ⟨(same true false).symm, (same true false).trans (same false true).symm,
    (same false true).trans (same false false).symm⟩

/-- Use the direct test for 2-41-3 as well. -/
theorem literal_theorem (n : ℕ) :
    countAvoid n true true = count2413 n ∧
    count2413 n = countAvoid n false true ∧
    countAvoid n false true = countAvoid n false false := by
  rw [← literal_count n]
  exact main_theorem n

/-- Baxter and Shattuck, Conjecture 22(2). -/
theorem baxter_shattuck (n : ℕ) : countAvoid n false true = countAvoid n true true := by
  exact ((main_theorem n).1.trans (main_theorem n).2.1).symm

end Lab
