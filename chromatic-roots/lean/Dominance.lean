import Phase
open Finset Filter Topology
namespace Chromatic
variable {ι : Type} [Fintype ι]

/-- Once one modulus is dominant, the functional falls below any fixed
    constant. For a real maximum, use the squared word and absorb the
    sign-changing factor into the coefficients before applying this lemma. -/
theorem dominance (v c : ι → ℂ) (j : ι) (A : ℝ) (hg : 1 < ‖v j‖)
    (hmax : ∀ i, i ≠ j → ‖v i‖ < ‖v j‖)
    (hphase : ((v j).im ≠ 0 ∧ c j ≠ 0) ∨ (v j = (‖v j‖ : ℂ) ∧ (c j).re < 0)) :
    ∃ n : ℕ, (∑ i, (c i * v i ^ n).re) < A := by
  classical
  let r := ‖v j‖
  have hr : 0 < r := lt_trans zero_lt_one hg
  let t (i : ι) := v i / (r : ℂ)
  let f (i : ι) (n : ℕ) := (c i * t i ^ n).re
  have neg : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop, f j n < -ε := by
    rcases hphase with ⟨hi, hc⟩ | ⟨he, hc⟩
    · have ht : ‖t j‖ = 1 := by
        dsimp [t]
        rw [norm_div, Complex.norm_of_nonneg hr.le]
        exact div_self hr.ne'
      have hti : (t j).im ≠ 0 := by
        dsimp [t]
        rw [Complex.div_ofReal_im]
        exact div_ne_zero hi hr.ne'
      refine ⟨‖c j‖/4, div_pos (norm_pos_iff.mpr hc) (by norm_num), ?_⟩
      rw [← neg_div]
      exact negative_phase ht hti hc
    · have ht : t j = 1 := (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hr.ne')).mpr he
      refine ⟨-(c j).re/2, by linarith, Eventually.frequently (Eventually.of_forall ?_)⟩
      intro n
      simp only [f, ht, one_pow, mul_one]
      linarith
  obtain ⟨ε, he, hf⟩ := neg
  let s := univ.erase j
  have decay (i : ι) (hi : i ∈ s) : Tendsto (f i) atTop (𝓝 0) := by
    have hn : ‖t i‖ < 1 := by
      dsimp [t]
      rw [norm_div, Complex.norm_of_nonneg hr.le]
      exact (div_lt_one hr).mpr (hmax i (mem_erase.mp hi).1)
    have hp := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).const_mul (c i)
    simpa [f, Function.comp_def] using (Complex.continuous_re.tendsto _).comp hp
  have H : Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (f := f) (a := fun _ => 0) s decay
  have H' : Tendsto (fun n : ℕ => A/r^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hg)
  have E : ∀ᶠ n : ℕ in atTop, (∑ i ∈ s, f i n) - A/r^n < ε :=
    (H.sub H').eventually_lt_const (by simpa)
  obtain ⟨n, hn, hn'⟩ := (hf.and_eventually E).exists
  have hsum : (∑ i, f i n) < A/r^n := by
    rw [← add_sum_erase _ _ (mem_univ j)]
    dsimp [s] at hn'
    linarith
  refine ⟨n, ?_⟩
  apply (div_lt_div_iff_of_pos_right (pow_pos hr n)).mp
  rw [div_eq_mul_inv, Finset.sum_mul]
  have heq (i : ι) : (c i * v i ^ n).re * (r^n)⁻¹ = f i n := by
    dsimp [f, t]
    rw [div_pow, ← Complex.ofReal_pow, ← mul_div_assoc, Complex.div_ofReal_re, div_eq_mul_inv]
  simp_rw [heq]
  exact hsum

/-- A factor with pairwise distinct moduli breaks ties, including ties
    between different complex embeddings. -/
theorem break_ties (u h : ι → ℂ) (growth : ∃ i, 1 < ‖u i‖)
    (nz : ∀ i, h i ≠ 0) (sep : Function.Injective (fun i => ‖h i‖)) :
    ∃ j, ∀ᶠ k : ℕ in atTop, 1 < ‖u j ^ k * h j‖ ∧
      ∀ i, i ≠ j → ‖u i ^ k * h i‖ < ‖u j ^ k * h j‖ := by
  classical
  obtain ⟨a, ha⟩ := growth
  obtain ⟨m, _, hm⟩ := exists_max_image univ (fun i => ‖u i‖) ⟨a, mem_univ _⟩
  let s := univ.filter (fun i => ‖u i‖ = ‖u m‖)
  obtain ⟨j, hj, hj'⟩ := exists_max_image s (fun i => ‖h i‖) ⟨m, by simp [s]⟩
  have hej : ‖u j‖ = ‖u m‖ := (mem_filter.mp hj).2
  have hbig : 1 < ‖u j‖ := hej.symm ▸ ha.trans_le (hm a (mem_univ a))
  have pos : 0 < ‖u j‖ := lt_trans zero_lt_one hbig
  have hh := norm_pos_iff.mpr (nz j)
  refine ⟨j, Eventually.and ?_ (eventually_all.mpr ?_)⟩
  · have he := (tendsto_pow_atTop_atTop_of_one_lt hbig).eventually (eventually_gt_atTop (1/‖h j‖))
    filter_upwards [he] with k hk
    rw [norm_mul, norm_pow]
    exact (div_lt_iff₀ hh).mp hk
  intro i
  by_cases hi : i = j
  · exact Eventually.of_forall fun _ hne => False.elim (hne hi)
  have hiu : ‖u i‖ ≤ ‖u j‖ := by rw [hej]; exact hm _ (mem_univ _)
  rcases hiu.eq_or_lt with he | hl
  · have hih := hj' i (mem_filter.mpr ⟨mem_univ _, he.trans hej⟩)
    have hlt : ‖h i‖ < ‖h j‖ := lt_of_le_of_ne hih (fun eq => hi (sep eq))
    apply Eventually.of_forall
    intro k _
    rw [norm_mul, norm_mul, norm_pow, norm_pow, he]
    exact mul_lt_mul_of_pos_left hlt (pow_pos pos _)
  · have ht : ‖‖u i‖ / ‖u j‖‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_lt_one pos).mpr hl
    have H := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht).const_mul ‖h i‖
    filter_upwards [H.eventually_lt_const (show ‖h i‖ * 0 < ‖h j‖ by simpa using hh)] with k hk _
    rw [div_pow, ← mul_div_assoc] at hk
    rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_comm _ ‖h i‖, mul_comm _ ‖h j‖]
    exact (div_lt_iff₀ (pow_pos pos _)).mp hk

#print axioms dominance
#print axioms break_ties

lemma phase_sign {c z : ℂ} (hc : c ≠ 0) (hz : z.im ≠ 0) :
    ∃ n : ℕ, (c*z^n).re < 0 := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr (by intro he; simp [he] at hz)
  have hn : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg hp.le, div_self hp.ne']
  have hi : (z / (‖z‖ : ℂ)).im ≠ 0 := by
    rw [Complex.div_ofReal_im]; exact div_ne_zero hz hp.ne'
  obtain ⟨n, h⟩ := (negative_phase hn hi hc).exists
  rw [div_pow, ← Complex.ofReal_pow, ← mul_div_assoc, Complex.div_ofReal_re] at h
  have h' : (c*z^n).re / ‖z‖^n < 0 := by linarith [norm_nonneg c]
  exact ⟨n, by simpa using (div_lt_iff₀ (pow_pos hp n)).mp h'⟩

/-- Work only on the support of the functional. A nonreal value of the
    auxiliary word can also be used as a phase adjustment. -/
theorem directional {K : Type} [Field K] (W : Submonoid K) (σ : ι → K →+* ℂ)
    (c : ι → ℂ) (hc : ∀ i, c i ≠ 0)
    (u h : K) (hu : u ∈ W) (hh : h ∈ W) (growth : ∃ i, 1 < ‖σ i u‖)
    (nz : ∀ i, σ i h ≠ 0) (sep : Function.Injective (fun i => ‖σ i h‖))
    (sign : ∀ i, (σ i h).im = 0 → ∃ b ∈ W, (c i * σ i b).re < 0) :
    ∃ w ∈ W, (∑ i, (c i * σ i (w-1)).re) < 0 := by
  obtain ⟨j, hj⟩ := break_ties (fun i => σ i u) (fun i => σ i h) growth nz sep
  obtain ⟨k, hk, hmax⟩ := hj.exists
  let v := u^k*h
  have hv := W.mul_mem (W.pow_mem hu k) hh
  have hg : 1 < ‖σ j v‖ := by simpa [v] using hk
  have hm (i) (hi : i ≠ j) : ‖σ i v‖ < ‖σ j v‖ := by simpa [v] using hmax i hi
  let A := ∑ i, (c i).re
  have claim : ∃ w ∈ W, (∑ i, (c i * σ i w).re) < A := by
    by_cases hr : (σ j v).im = 0
    · have hb : ∃ b ∈ W, (c j * σ j b).re < 0 := by
        by_cases hreal : (σ j h).im = 0
        · exact sign j hreal
        obtain ⟨n, hn⟩ := phase_sign (hc j) hreal
        exact ⟨h^n, W.pow_mem hh n, by rw [map_pow]; exact hn⟩
      obtain ⟨b, hb, hneg⟩ := hb
      have he : σ j v ^ 2 = (‖σ j v ^ 2‖ : ℂ) := by
        obtain ⟨r, he⟩ := Complex.conj_eq_iff_real.mp (Complex.conj_eq_iff_im.mpr hr)
        rw [he, ← Complex.ofReal_pow, Complex.norm_of_nonneg (sq_nonneg _)]
      have hg2 : 1 < ‖σ j v ^ 2‖ := by rw [norm_pow]; nlinarith
      have hm2 (i) (hi : i ≠ j) : ‖σ i v ^ 2‖ < ‖σ j v ^ 2‖ := by
        rw [norm_pow, norm_pow]
        exact pow_lt_pow_left₀ (hm i hi) (norm_nonneg _) (by decide)
      obtain ⟨n, hn⟩ := dominance (fun i => σ i v ^ 2) (fun i => c i * σ i b)
        j A hg2 hm2 (.inr ⟨he, hneg⟩)
      exact ⟨b * (v^2)^n, W.mul_mem hb (W.pow_mem (W.pow_mem hv 2) n),
        by simpa only [map_mul, map_pow, mul_assoc] using hn⟩
    · obtain ⟨n, hn⟩ := dominance (fun i => σ i v) c j A hg hm (.inl ⟨hr, hc j⟩)
      exact ⟨v^n, W.pow_mem hv n, by simpa only [map_pow] using hn⟩
  obtain ⟨w, hw, hlast⟩ := claim
  refine ⟨w, hw, ?_⟩
  simp only [map_sub, map_one, mul_sub, mul_one, Complex.sub_re, Finset.sum_sub_distrib]
  exact sub_neg.mpr hlast

#print axioms directional
end Chromatic
