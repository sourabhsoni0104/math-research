import Lab.Algebra
import Lab.Walk
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Module.End

/-! # The two generating series of stack histories -/
namespace Lab
open PowerSeries

abbrev Vec := ℕ → ℤ
abbrev Op := Module.End ℤ Vec
abbrev FPS := PowerSeries Op

def up : Op where
  toFun f i := f (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def down : Op where
  toFun f i := Nat.casesOn i 0 f
  map_add' f g := by funext i; cases i <;> simp
  map_smul' r f := by funext i; cases i <;> simp

def cum : Op where
  toFun f i := ∑ j ∈ Finset.range (i + 1), f j
  map_add' f g := by funext i; simp [Finset.sum_add_distrib]
  map_smul' r f := by funext i; simp [Finset.mul_sum]

noncomputable abbrev U : FPS := C up
noncomputable abbrev S : FPS := C down
noncomputable abbrev L : FPS := C cum

lemma us_op : U * S = 1 := by
  rw [U, S, ← map_mul, ← map_one (C (R := Op))]
  congr 1

lemma ls_op : L * (1 - S) = 1 := by
  have h : cum * (1 - down) = 1 := by
    ext f i
    change (∑ j ∈ Finset.range (i + 1), (f j - down f j)) = f i
    induction i with
    | zero => simp [down]
    | succ i ih =>
      rw [Finset.sum_range_succ, ih]
      change f i + (f (i + 1) - f i) = _
      omega
  simpa only [map_mul, map_sub, map_one] using congrArg (C (R := Op)) h

lemma sl_op : (1 - S) * L = 1 := by
  have h : (1 - down) * cum = 1 := by
    ext f i
    cases i with
    | zero => simp [cum, down]
    | succ i =>
      change (∑ j ∈ Finset.range (i + 1 + 1), f j) - (∑ j ∈ Finset.range (i + 1), f j) = f (i + 1)
      rw [Finset.sum_range_succ, add_sub_cancel_left]
  simpa only [map_mul, map_sub, map_one] using congrArg (C (R := Op)) h

private lemma walk_add (s : Bool) (n : ℕ) (w : Word) (f g : Word → ℤ) :
    walk s n w (fun x => f x + g x) = walk s n w f + walk s n w g := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [walk, ih, List.sum_map_add]

private lemma walk_scale (s : Bool) (n : ℕ) (w : Word) (f : Word → ℤ) (c : ℤ) :
    walk s n w (fun x => c * f x) = c * walk s n w f := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [walk, ih, List.sum_map_mul_left]

noncomputable def series (s : Bool) (obs : Vec → Word → ℤ)
    (add : ∀ f g w, obs (f + g) w = obs f w + obs g w)
    (scale : ∀ c : ℤ, ∀ f w, obs (c • f) w = c * obs f w) : FPS :=
  PowerSeries.mk fun n =>
    { toFun := fun f i => walk s n [i] (obs f)
      map_add' := by
        intro f g
        funext i
        rw [show obs (f + g) = _ from funext (add f g), walk_add]
        rfl
      map_smul' := by
        intro c f
        funext i
        rw [show obs (c • f) = _ from funext (scale c f), walk_scale]
        rfl }

noncomputable def A (s : Bool) := series s aw
  (by intros; unfold aw; split <;> simp)
  (by intros; unfold aw; split <;> simp)
noncomputable def Q (s : Bool) := series s qw
  (by intros; unfold qw; split <;> simp)
  (by intros; unfold qw; split <;> simp)
noncomputable def K (s : Bool) := series s (fun f w => f (rootVal s w))
  (by intros; rfl) (by intros; rfl)

lemma coeffA (s : Bool) (n i : ℕ) (f : Vec) : coeff n (A s) f i = av s n i f := by
  rw [A, series, coeff_mk]; rfl
lemma coeffQ (s : Bool) (n i : ℕ) (f : Vec) : coeff n (Q s) f i = qv s n i f := by
  rw [Q, series, coeff_mk]; rfl
lemma coeffK (s : Bool) (n i : ℕ) (f : Vec) : coeff n (K s) f i = kv s n i f := by
  rw [K, series, coeff_mk]; rfl

def agree (n : ℕ) (a b : FPS) : Prop := ∀ i < n, coeff i a = coeff i b

private lemma agree_mul {n : ℕ} {a b c d : FPS} (h : agree n a b) (k : agree n c d) :
    agree n (a * c) (b * d) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have := Finset.mem_antidiagonal.mp hp
  rw [h p.1 (by omega), k p.2 (by omega)]

private lemma agree_self {n : ℕ} {a : FPS} : agree n a a := fun _ _ => rfl

private lemma agree_add {n : ℕ} {a b c d : FPS} (h : agree n a b) (k : agree n c d) :
    agree n (a + c) (b + d) := by
  intro i hi
  rw [map_add, map_add, h i hi, k i hi]

private lemma unique_fp {a b c : FPS} (F : FPS → FPS)
    (ha : a = c + X * F a) (hb : b = c + X * F b)
    (hf : ∀ n x y, agree n x y → agree n (F x) (F y)) : a = b := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have eq := hf n a b ih
    rw [ha, hb, map_add, map_add]
    cases n with
    | zero => rw [coeff_zero_X_mul, coeff_zero_X_mul]
    | succ k => rw [coeff_succ_X_mul, coeff_succ_X_mul, eq k (by omega)]

private lemma shift_zero (d : FPS) (h : d = S * d * U) : d = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  have e := congrArg (coeff n) h
  rw [U, S, coeff_mul_C, coeff_C_mul] at e
  ext f i
  induction i generalizing f with
  | zero => rw [e]; rfl
  | succ i ih =>
    rw [e]
    exact ih (up f)

theorem series_equal
    (ha : ∀ s, A s = 1 - S * U + X * (K s * L * A s * U))
    (hk : K false = A false + S * K false * U)
    (hk' : K true = 1 + L * Q true * U)
    (hq : Q true = X * (K true + K true * L * Q true)) :
    K false = K true := by
  have kill (d : FPS) (hd : d = X * K false * L * d * U) : d = 0 := by
    apply unique_fp (c := 0) (fun t => K false * L * t * U)
    · simpa only [zero_add, mul_assoc] using hd
    · simp
    · intro n x y h
      exact agree_mul (agree_mul agree_self h) agree_self
  obtain ⟨q, eqK, eqQ⟩ := kernel_identity U S L X (K false) (A false)
    us_op ls_op sl_op (fun a => (commute_X a).eq) hk
    (by simpa only [mul_assoc] using ha false) kill shift_zero
  let f : FPS → FPS := fun t => (1 + L * t * U) + (1 + L * t * U) * L * t
  have eq : q = Q true := by
    apply unique_fp (c := 0) f
    · rw [zero_add]; unfold f; rw [← eqK]; exact eqQ
    · rw [zero_add]; unfold f; rw [← hk']; exact hq
    · intro n a b h
      have t : agree n (1 + L * a * U) (1 + L * b * U) :=
        agree_add agree_self (agree_mul (agree_mul agree_self h) agree_self)
      exact agree_add t (agree_mul (agree_mul t agree_self) h)
  have ek : K false = K true := by rw [eqK, eq, ← hk']
  exact ek

end Lab
