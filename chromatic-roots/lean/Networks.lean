import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Chromatic
namespace Network
variable {K : Type} [Field K]

/-- Conditional counts with prescribed terminal colors. -/
structure Counts (K : Type) where
  same : K
  diff : K

def ratio (c : Counts K) := c.same / c.diff

def parallel (c d : Counts K) : Counts K :=
  ⟨c.same*d.same, c.diff*d.diff⟩

def series (q : K) (c d : Counts K) : Counts K :=
  ⟨c.same*d.same + (q-1)*c.diff*d.diff,
    c.same*d.diff + c.diff*d.same + (q-2)*c.diff*d.diff⟩

lemma parallel_ratio (c d : Counts K) : ratio (parallel c d) = ratio c * ratio d := by
  simp only [parallel, ratio, div_mul_div_comm]

lemma series_ratio (q : K) (c : Counts K) (hd : c.diff ≠ 0)
    (hs : (series q c c).diff ≠ 0) :
    2*ratio c + q-2 ≠ 0 ∧
    ratio (series q c c) = ((ratio c)^2+q-1)/(2*ratio c+q-2) := by
  have he : (series q c c).diff = (2*ratio c+q-2)*c.diff^2 := by
    simp only [series, ratio]
    field_simp
    ring
  have he' : (series q c c).same = ((ratio c)^2+q-1)*c.diff^2 := by
    simp only [series, ratio]
    field_simp
    ring
  constructor
  · intro h; rw [he, h, zero_mul] at hs; contradiction
  · unfold ratio at *
    rw [he, he', mul_div_mul_right _ _ (pow_ne_zero _ hd)]

/-- A path on n edges, initialized by the identity transition matrix. -/
def path (q : K) : ℕ → Counts K
  | 0 => ⟨1,0⟩
  | n+1 => ⟨(q-1)*(path q n).diff, (path q n).same+(q-2)*(path q n).diff⟩

theorem path_counts (q : K) (n : ℕ) :
    (path q n).same - (path q n).diff = (-1)^n ∧
    (path q n).same + (q-1)*(path q n).diff = (q-1)^n := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    simp only [path, pow_succ, ← ih.1, ← ih.2]
    constructor <;> ring

theorem path_ratio (q : K) (n : ℕ) (hq : q ≠ 0) (hd : (path q n).diff ≠ 0) :
    ratio (path q n) = 1 + q/((1-q)^n-1) := by
  obtain ⟨a,b⟩ := path_counts q n
  have h : (1-q)^n-1 = q * (path q n).diff / ((-1 : K)^n) := by
    apply (eq_div_iff (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))).mpr
    rw [sub_mul, ← mul_pow, show (1-q)*(-1) = q-1 by ring, ← b, one_mul, ← a]
    ring
  rw [h]
  unfold ratio
  have he : (path q n).same = (-1)^n + (path q n).diff := sub_eq_iff_eq_add.mp a
  rw [he]
  field_simp
  ring

/-- The first component is the product when all named colors differ.
    The second sums the products where exactly one named color agrees. -/
def palette : List (Counts K) → K × K
  | [] => (1,0)
  | c :: l => (c.diff*(palette l).1, c.same*(palette l).1 + c.diff*(palette l).2)

theorem palette_factor (l : List (Counts K)) (hd : ∀ c ∈ l, c.diff ≠ 0) :
    (palette l).2 = (palette l).1 * (l.map ratio).sum := by
  induction l with
  | nil => simp [palette]
  | cons c l ih =>
    have hc := hd c (by simp)
    have ht := ih (fun d h => hd d (List.mem_cons_of_mem _ h))
    simp only [palette, List.map_cons, List.sum_cons, ht, ratio]
    field_simp

theorem palette_zero (x : K) (S : ℕ) (l : List (Counts K))
    (hd : ∀ c ∈ l, c.diff ≠ 0)
    (he : x - S - (l.length : K) + (l.map ratio).sum = 0) :
    (x - S - (l.length : K)) * (palette l).1 + (palette l).2 = 0 := by
  rw [palette_factor l hd, mul_comm _ (palette l).1, ← mul_add, he, mul_zero]

#print axioms series_ratio
#print axioms path_ratio
#print axioms palette_zero
end Network
end Chromatic
