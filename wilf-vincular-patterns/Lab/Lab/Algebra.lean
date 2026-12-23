import Mathlib.Tactic.NoncommRing

/-! # An identity for a stack with two possible update rules -/
namespace Lab

/-- U removes the first coordinate, S shifts in zero, L takes partial sums.
The variable z counts insertions. Only the two last hypotheses use the
specific power series realization of this ring. -/
theorem kernel_identity {R : Type} [Ring R] (U S L z K A : R)
    (us : U * S = 1) (ls : L * (1 - S) = 1) (sl : (1 - S) * L = 1)
    (central : ∀ x, x * z = z * x)
    (hK : K = A + S * K * U)
    (hA : A = 1 - S * U + z * K * L * A * U)
    (kill : ∀ d : R, d = z * K * L * d * U → d = 0)
    (shift : ∀ d : R, d = S * d * U → d = 0) :
    ∃ Q : R, K = 1 + L * Q * U ∧ Q = z * (K + K * L * Q) := by
  let T := K - 1
  let B := K * S - S * K
  let M := 1 + S * L * K
  let Y := T * S
  have lu : L * S = L - 1 := by
    rw [mul_sub, mul_one] at ls
    exact eq_sub_iff_add_eq.mpr (by rw [← ls, add_sub_cancel])
  have su : S * L = L - 1 := by
    rw [sub_mul, one_mul] at sl
    exact eq_sub_iff_add_eq.mpr (by rw [← sl, add_sub_cancel])
  have ak : A = K - S * K * U := eq_sub_of_add_eq hK.symm
  have bs : B = A * S := by
    rw [ak, sub_mul, mul_assoc (S * K), us, mul_one]
  have bz : B = z * K * L * A := by
    conv => lhs; rw [bs, hA]
    rw [add_mul, mul_assoc (z * K * L * A), us, mul_one, sub_mul, one_mul,
        mul_assoc S, us, mul_one, sub_self, zero_add]
  have buf : A = 1 - S * U + B * U := by rw [bz]; exact hA
  have ts : T = Y * U := by
    change K - 1 = (K - 1) * S * U
    calc
      _ = B * U + S * (K - 1) * U := by
        conv => lhs; rw [hK, buf]
        noncomm_ring
      _ = _ := by unfold B; noncomm_ring
  have yb : Y = S * T + B := by unfold Y T B; noncomm_ring
  have ta : T * A = T * B * U := by
    rw [buf, mul_add, mul_sub, mul_one, ← mul_assoc, ← mul_assoc]
    change T - Y * U+_ = _
    rw [← ts, sub_self, zero_add]
  have kl : K * L = L * K + L * B * L := by
    have m : L * B * L = K * L - L * K := by
      unfold B
      rw [mul_sub, sub_mul, ← mul_assoc L S, lu, ← mul_assoc L K S,
          mul_assoc (L * K) S L, su]
      noncomm_ring
    rw [m]; noncomm_ring
  have am : A * M = A + B * L * K := by
    unfold M
    rw [mul_add, mul_one, ← mul_assoc, ← mul_assoc, ← bs]
  have comm : B * M = K * B := by
    apply sub_eq_zero.mp
    apply kill
    have aux : A * M - K * A - B * L * A = (B * M - K * B) * U := by
      have e : K * A = A + T * B * U := by rw [← ta]; unfold T; noncomm_ring
      rw [am, e]
      have diff : B * L * K - B * L * A = B * S * L * K * U := by
        rw [← mul_sub, ak, sub_sub_cancel, ← mul_assoc (B * L), ← mul_assoc (B * L),
          mul_assoc B L S, lu, mul_assoc B S L, su]
      calc
        _ = B * L * K - B * L * A - T * B * U := by noncomm_ring
        _ = _ := by rw [diff]; unfold M T; noncomm_ring
    calc
      _ = z * K * (L * (A * M - K * A - B * L * A)) := by
        conv => lhs; rw [bz]
        have kl' : L * K + L * B * L = K * L := kl.symm
        have k1 := congrArg (fun x => x * A) kl'
        rw [add_mul] at k1
        rw [mul_assoc (z * K * L) A M, ← mul_assoc K (z * K * L) A,
          ← mul_assoc K (z * K) L, ← mul_assoc K z K, central K]
        simp only [mul_assoc] at k1 ⊢
        rw [← k1]; noncomm_ring
      _ = _ := by rw [aux]; noncomm_ring
  have e : (1 - S) * (K * M) = K + K * Y := by
    have t : (1 - S) * M = 1 + S * T := by
      unfold M T
      rw [su, mul_add, ← mul_assoc, mul_sub (1 - S) L 1, sl]
      noncomm_ring
    calc
      _ = K * ((1 - S) * M) + B * M := by unfold B; noncomm_ring
      _ = _ := by rw [comm, t, yb]; noncomm_ring
  have w : Y = z * K * M := by
    apply sub_eq_zero.mp
    apply shift
    have r : Y - z * K * M = (S * Y + z * K * Y - z * K * S * L * K) * U := by
      have m : L * A - M = T - S * L * K * U := by
        rw [ak, mul_sub, ← mul_assoc, ← mul_assoc, lu]
        unfold M T
        rw [su]; noncomm_ring
      calc
        _ = S * T + z * K * (L * A - M) := by rw [yb, bz]; noncomm_ring
        _ = _ := by rw [m, ts]; noncomm_ring
    calc
      _ = (S * Y + z * K * Y - z * K * S * L * K) * U := r
      _ = _ := by
        have j : (1 - S) * (z * K * M) = z * K + z * K * Y := by
          rw [mul_assoc z K M, ← mul_assoc, central, mul_assoc, e]; noncomm_ring
        rw [sub_mul, one_mul] at j
        have p : S * (z * K * M) = z * K * M - (z * K + z * K * Y) :=
          eq_sub_iff_add_eq.mpr (by rw [← j, add_sub_cancel])
        have q : z * K * M = z * K + z * K * S * L * K := by unfold M; noncomm_ring
        rw [mul_sub S, p, q]; noncomm_ring
  refine ⟨(1 - S) * Y, ?_, ?_⟩
  · rw [← mul_assoc L, ls, one_mul, ← ts]; unfold T; noncomm_ring
  · rw [← mul_assoc (K * L), mul_assoc K L (1 - S), ls, mul_one]
    conv => lhs; rw [w, mul_assoc z, ← mul_assoc, central, mul_assoc, e]

end Lab
