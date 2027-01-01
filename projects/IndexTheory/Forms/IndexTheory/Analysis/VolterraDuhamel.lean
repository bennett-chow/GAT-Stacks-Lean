import IndexTheory.Analysis.VolterraSeries
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Duhamel's formula and Volterra series with singular kernels

Time convolution with a left factor bounded but possibly singular at `0`, uniqueness of bounded
solutions of `D = D # R`, the series solving `X = F + X # R`, and the Duhamel comparison: if
`E = Q + E # R` with `‖R_s‖ ≤ C e^{-c/s}`, then `‖E_t - Q_t‖` is `O(e^{-c/t})`; also for integral
kernels.
-/
noncomputable section
open Set Filter Topology MeasureTheory intervalIntegral

namespace IndexTheory

/-! ### Mixed time convolutions, singular left factors and uniqueness

`gconv m A B t = ∫₀ᵗ m (A (t - s)) (B s) ds` for a bounded bilinear `m : 𝒜₁ →L 𝒜₂ →L 𝒜₃`. The left
factor may be singular at time `0` (continuous only on `(0, ∞)`, but bounded: for heat kernels, the
`L¹`-column norm of a Gaussian kernel is bounded although its sup norm blows up). Bounds,
integrability, and uniqueness of bounded solutions of the homogeneous Volterra equation. -/

namespace Volterra

variable {𝒜₁ 𝒜₂ 𝒜₃ : Type*} [NormedAddCommGroup 𝒜₁] [NormedSpace ℝ 𝒜₁]
  [NormedAddCommGroup 𝒜₂] [NormedSpace ℝ 𝒜₂] [NormedAddCommGroup 𝒜₃] [NormedSpace ℝ 𝒜₃]

/-- Time convolution with a bilinear map between possibly different spaces. -/
def gconv (m : 𝒜₁ →L[ℝ] 𝒜₂ →L[ℝ] 𝒜₃) (A : ℝ → 𝒜₁) (B : ℝ → 𝒜₂) (t : ℝ) : 𝒜₃ :=
  ∫ s in (0 : ℝ)..t, m (A (t - s)) (B s)

theorem conv_eq_gconv {𝒜 : Type*} [NormedAddCommGroup 𝒜] [NormedSpace ℝ 𝒜]
    (m : 𝒜 →L[ℝ] 𝒜 →L[ℝ] 𝒜) (A B : ℝ → 𝒜) : conv m A B = gconv m A B := rfl

/-- Pointwise bound: `‖(A # B)(t)‖ ≤ ‖m‖ a b t` when `‖A‖ ≤ a` and `‖B‖ ≤ b` on `[0, T]`. -/
theorem norm_gconv_le (m : 𝒜₁ →L[ℝ] 𝒜₂ →L[ℝ] 𝒜₃) {A : ℝ → 𝒜₁} {B : ℝ → 𝒜₂} {a b T : ℝ}
    (ha : 0 ≤ a) (hA : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ a) (hB : ∀ s ∈ Icc 0 T, ‖B s‖ ≤ b)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖gconv m A B t‖ ≤ ‖m‖ * a * b * t := by
  have hpt : ∀ s ∈ Ioc (0 : ℝ) t, ‖m (A (t - s)) (B s)‖ ≤ ‖m‖ * a * b := by
    intro s hs
    have h1 := hA (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have h2 := hB s ⟨hs.1.le, hs.2.trans ht.2⟩
    exact (m.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 m.opNorm_nonneg)
      h2 (norm_nonneg _) (mul_nonneg m.opNorm_nonneg ha))
  have h := norm_integral_le_of_norm_le_const_ae (a := 0) (b := t) (C := ‖m‖ * a * b)
    (f := fun s => m (A (t - s)) (B s)) (Eventually.of_forall fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      exact hpt s hs)
  rw [sub_zero, abs_of_nonneg ht.1] at h
  exact h

/-- Integrability of the convolution integrand when the left factor is continuous on `(0, ∞)`
and bounded, and the right factor is continuous. -/
theorem intervalIntegrable_gconv (m : 𝒜₁ →L[ℝ] 𝒜₂ →L[ℝ] 𝒜₃) {A : ℝ → 𝒜₁} {B : ℝ → 𝒜₂}
    {a b T : ℝ} (hAc : ContinuousOn A (Ioc 0 T)) (hBc : Continuous B)
    (hA : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ a) (hB : ∀ s ∈ Icc 0 T, ‖B s‖ ≤ b) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => m (A (t - s)) (B s)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have hcont : ContinuousOn (fun s => m (A (t - s)) (B s)) (Ioo 0 t) := by
    refine ((m.continuous.comp_continuousOn (hAc.comp (continuous_const.sub continuous_id).continuousOn
      ?_)).clm_apply hBc.continuousOn)
    intro s hs
    exact ⟨sub_pos.mpr hs.2, show t - s ≤ T by linarith [hs.1, ht.2]⟩
  have hmeas : AEStronglyMeasurable (fun s => m (A (t - s)) (B s)) (volume.restrict (Ioc 0 t)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  refine Integrable.mono' (g := fun _ => ‖m‖ * a * b) (integrable_const _) hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun s hs => ?_
  have h1 := hA (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have h2 := hB s ⟨hs.1.le, hs.2.trans ht.2⟩
  exact (m.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 m.opNorm_nonneg)
    h2 (norm_nonneg _) (mul_nonneg m.opNorm_nonneg ((norm_nonneg _).trans h1)))

/-- **Uniqueness for the homogeneous Volterra equation**: a bounded `D` with `D = D # R` on
`[0, T]` vanishes there. -/
theorem eq_zero_of_eq_gconv (m : 𝒜₁ →L[ℝ] 𝒜₂ →L[ℝ] 𝒜₁) {D : ℝ → 𝒜₁} {R : ℝ → 𝒜₂}
    {K C T : ℝ} (hC : 0 ≤ C) (hD : ∀ s ∈ Icc 0 T, ‖D s‖ ≤ K)
    (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C) (heq : ∀ t ∈ Icc 0 T, D t = gconv m D R t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : D t = 0 := by
  have hmC : 0 ≤ ‖m‖ * C := mul_nonneg m.opNorm_nonneg hC
  have key : ∀ k : ℕ, ∀ t ∈ Icc 0 T, ‖D t‖ ≤ K * (‖m‖ * C * t) ^ k / k.factorial := by
    intro k
    induction k with
    | zero => intro t ht; simpa using hD t ht
    | succ k ih =>
      intro t ht
      rw [heq t ht, gconv]
      have hpt : ∀ s ∈ Ioc (0 : ℝ) t, ‖m (D (t - s)) (R s)‖ ≤
          (‖m‖ * C) * (K * (‖m‖ * C) ^ k / k.factorial) * (t - s) ^ k := by
        intro s hs
        have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
        have h1 := ih (t - s) hts
        have h2 := hR s ⟨hs.1.le, hs.2.trans ht.2⟩
        calc ‖m (D (t - s)) (R s)‖ ≤ ‖m‖ * ‖D (t - s)‖ * ‖R s‖ := m.le_opNorm₂ _ _
          _ ≤ ‖m‖ * (K * (‖m‖ * C * (t - s)) ^ k / k.factorial) * C :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 m.opNorm_nonneg) h2 (norm_nonneg _)
              (mul_nonneg m.opNorm_nonneg ((norm_nonneg _).trans h1))
          _ = (‖m‖ * C) * (K * (‖m‖ * C) ^ k / k.factorial) * (t - s) ^ k := by
            rw [mul_pow]; ring
      have hint : IntervalIntegrable
          (fun s => (‖m‖ * C) * (K * (‖m‖ * C) ^ k / k.factorial) * (t - s) ^ k) volume 0 t :=
        (continuous_const.mul ((continuous_const.sub continuous_id).pow k)).intervalIntegrable _ _
      refine (norm_integral_le_of_norm_le ht.1 (Eventually.of_forall hpt) hint).trans
        (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
        (fun x => x ^ k) t, sub_self, sub_zero, integral_pow, Nat.factorial_succ, mul_pow]
      push_cast
      field_simp
      ring
  have hlim : Tendsto (fun k : ℕ => K * ((‖m‖ * C * t) ^ k / k.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (‖m‖ * C * t)).const_mul K
  have hle : ∀ k : ℕ, ‖D t‖ ≤ K * ((‖m‖ * C * t) ^ k / k.factorial) := fun k => by
    rw [← mul_div_assoc]; exact key k t ht
  have h0 : ‖D t‖ ≤ 0 := ge_of_tendsto' hlim hle
  exact norm_le_zero_iff.mp h0

end Volterra

namespace Volterra

variable {𝒜₁ 𝒜₂ 𝒜₃ : Type*} [NormedAddCommGroup 𝒜₁] [NormedSpace ℝ 𝒜₁]
  [NormedAddCommGroup 𝒜₂] [NormedSpace ℝ 𝒜₂] [NormedAddCommGroup 𝒜₃] [NormedSpace ℝ 𝒜₃]



private theorem gconv_eq_indicator (m : 𝒜₁ →L[ℝ] 𝒜₂ →L[ℝ] 𝒜₃) (A : ℝ → 𝒜₁) (B : ℝ → 𝒜₂)
    {T t : ℝ} (ht : t ∈ Icc 0 T) :
    gconv m A B t = ∫ u in (0 : ℝ)..T, (Iic t).indicator (fun u => m (A u) (B (t - u))) u := by
  have hf : (fun s => m (A (t - s)) (B s)) =
      fun s => (fun u => m (A u) (B (t - u))) (t - s) := by
    funext s; simp
  rw [gconv, hf, intervalIntegral.integral_comp_sub_left (fun u => m (A u) (B (t - u))) t,
    sub_self, sub_zero]
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le (ht.1.trans ht.2),
    setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right ht.2]

/-- **Continuity of a convolution with a singular bounded left factor.** -/
theorem continuousOn_gconv (m : 𝒜₁ →L[ℝ] 𝒜₂ →L[ℝ] 𝒜₃) {A : ℝ → 𝒜₁} {B : ℝ → 𝒜₂} {a T : ℝ}
    (hT : 0 ≤ T) (hAc : ContinuousOn A (Ioc 0 T)) (hBc : Continuous B) (hA : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ a) :
    ContinuousOn (gconv m A B) (Icc 0 T) := by
  set F : ℝ → ℝ → 𝒜₃ := fun t u => (Iic t).indicator (fun u => m (A u) (B (t - u))) u with hF
  have hcont : Continuous fun t => ∫ u in (0 : ℝ)..T, F t u := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨β, hβ⟩ := (isCompact_Icc (a := t₀ - 1 - T) (b := t₀ + 1)).exists_bound_of_continuousOn
      hBc.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => ‖m‖ * a * β)
      ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun t => ?_
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Iic
      have hc : ContinuousOn (fun u => m (A u) (B (t - u))) (Ioc 0 T) :=
        (m.continuous.comp_continuousOn hAc).clm_apply
          (hBc.comp (continuous_const.sub continuous_id)).continuousOn
      rw [uIoc_of_le hT]; exact hc.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhds (show t₀ - 1 < t₀ by linarith) (show t₀ < t₀ + 1 by linarith)]
        with t ht
      refine Eventually.of_forall fun u hu => ?_
      have hu' : u ∈ Ioc 0 T := by rwa [uIoc_of_le hT] at hu
      by_cases hut : u ∈ Iic t
      · simp only [hF, indicator_of_mem hut]
        have h1 := hA u ⟨hu'.1.le, hu'.2⟩
        have h2 := hβ (t - u) ⟨by linarith [ht.1, hu'.2], by linarith [ht.2, hu'.1]⟩
        have hβ0 : 0 ≤ β := (norm_nonneg _).trans h2
        exact (m.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 m.opNorm_nonneg)
          h2 (norm_nonneg _) (mul_nonneg m.opNorm_nonneg ((norm_nonneg _).trans h1)))
      · simp only [hF, indicator_of_notMem hut, norm_zero]
        have h1 := hA u ⟨hu'.1.le, hu'.2⟩
        have hb := hβ t₀ ⟨by linarith, by linarith⟩
        exact mul_nonneg (mul_nonneg m.opNorm_nonneg ((norm_nonneg _).trans h1))
          ((norm_nonneg _).trans hb)
    · have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t₀ := by
        rw [ae_iff]; simp
      filter_upwards [hne] with u hu _
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · have hev : ∀ᶠ t in 𝓝 t₀, F t u = m (A u) (B (t - u)) := by
          filter_upwards [Ioi_mem_nhds hlt] with t ht
          simp only [hF, indicator_of_mem (Set.mem_Iic.mpr (Set.mem_Ioi.mp ht).le)]
        refine ContinuousAt.congr ?_ (hev.mono fun _ h => h.symm)
        exact (continuous_const.clm_apply (hBc.comp (continuous_id.sub continuous_const))).continuousAt
      · have hev : ∀ᶠ t in 𝓝 t₀, F t u = 0 := by
          filter_upwards [Iio_mem_nhds hgt] with t ht
          simp only [hF, indicator_of_notMem (fun h => absurd (Set.mem_Iic.mp h) (not_le.mpr (Set.mem_Iio.mp ht)))]
        exact ContinuousAt.congr continuousAt_const (hev.mono fun _ h => h.symm)
  exact hcont.continuousOn.congr fun t ht => gconv_eq_indicator m A B ht

end Volterra

namespace Volterra

section Forced
variable {𝒜 : Type*} [NormedAddCommGroup 𝒜] [NormedSpace ℝ 𝒜] (m : 𝒜 →L[ℝ] 𝒜 →L[ℝ] 𝒜)

/-- Iterates of the forced Volterra equation `X = F + X # R`: `fiter 0 = F`,
`fiter (k+1) = fiter k # R`. -/
def fiter (F R : ℝ → 𝒜) : ℕ → ℝ → 𝒜
  | 0 => F
  | k + 1 => conv m (fiter F R k) R

/-- The solution `Σ_k F # R^{#k}` of `X = F + X # R`. -/
def fseries (F R : ℝ → 𝒜) (t : ℝ) : 𝒜 := ∑' k, fiter m F R k t

variable {F R : ℝ → 𝒜} {K C c T : ℝ}

theorem norm_fiter_le_exp (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hF : ∀ s ∈ Icc 0 T, ‖F s‖ ≤ K * Real.exp (-c / s)) (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖fiter m F R k t‖ ≤ K * (‖m‖ * C) ^ k * t ^ k / k.factorial * Real.exp (-c / t) := by
  induction k generalizing t with
  | zero => show ‖F t‖ ≤ _; simpa using hF t ht
  | succ k ih =>
    show ‖∫ s in (0 : ℝ)..t, m (fiter m F R k (t - s)) (R s)‖ ≤ _
    set c' : ℝ := K * (‖m‖ * C) ^ k / k.factorial * (‖m‖ * C) * Real.exp (-c / t) with hc'
    have hpt : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) t →
        ‖m (fiter m F R k (t - s)) (R s)‖ ≤ c' * (t - s) ^ k := by
      have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by rw [ae_iff]; simp
      filter_upwards [hne] with s hst hs
      have hlt : s < t := lt_of_le_of_ne hs.2 hst
      have hts : t - s ∈ Icc 0 T := ⟨by linarith, by linarith [hs.1, ht.2]⟩
      have h1 := ih hts
      have h2 := hR s ⟨hs.1.le, hs.2.trans ht.2⟩
      have hw : Real.exp (-c / (t - s)) ≤ Real.exp (-c / t) := by
        rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hc (by linarith) (by linarith [hs.1])
      have hA0 : 0 ≤ K * (‖m‖ * C) ^ k * (t - s) ^ k / k.factorial :=
        le_of_mul_le_mul_right (by simpa using (norm_nonneg _).trans h1) (Real.exp_pos (-c / (t - s)))
      calc ‖m (fiter m F R k (t - s)) (R s)‖
          ≤ ‖m‖ * ‖fiter m F R k (t - s)‖ * ‖R s‖ := m.le_opNorm₂ _ _
        _ ≤ ‖m‖ * (K * (‖m‖ * C) ^ k * (t - s) ^ k / k.factorial * Real.exp (-c / (t - s))) * C :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 m.opNorm_nonneg) h2 (norm_nonneg _)
            (mul_nonneg m.opNorm_nonneg ((norm_nonneg _).trans h1))
        _ ≤ ‖m‖ * (K * (‖m‖ * C) ^ k * (t - s) ^ k / k.factorial * Real.exp (-c / t)) * C := by
          gcongr
        _ = c' * (t - s) ^ k := by rw [hc']; ring
    have hint : IntervalIntegrable (fun s => c' * (t - s) ^ k) volume 0 t :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow k)).intervalIntegrable _ _
    refine (norm_integral_le_of_norm_le ht.1 hpt hint).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun x => x ^ k) t, sub_self, sub_zero, integral_pow, hc', Nat.factorial_succ]
    push_cast
    field_simp
    ring

private theorem norm_fiter_le' (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hF : ∀ s ∈ Icc 0 T, ‖F s‖ ≤ K * Real.exp (-c / s)) (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖fiter m F R k t‖ ≤ K * Real.exp (-c / t) * ((‖m‖ * C * T) ^ k / k.factorial) := by
  have hmC : 0 ≤ ‖m‖ * C := mul_nonneg m.opNorm_nonneg hC
  have hle : ‖m‖ * C * t ≤ ‖m‖ * C * T := mul_le_mul_of_nonneg_left ht.2 hmC
  calc ‖fiter m F R k t‖ ≤ K * (‖m‖ * C) ^ k * t ^ k / k.factorial * Real.exp (-c / t) :=
        norm_fiter_le_exp m hC hc hF hR k ht
    _ = K * Real.exp (-c / t) * ((‖m‖ * C * t) ^ k / k.factorial) := by rw [mul_pow]; ring
    _ ≤ K * Real.exp (-c / t) * ((‖m‖ * C * T) ^ k / k.factorial) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hmC ht.1) hle k) (Nat.cast_nonneg _))
          (mul_nonneg hK (Real.exp_pos _).le)

private theorem s10_exp_le (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) : Real.exp (-c / t) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht

theorem continuousOn_fiter (hT : 0 ≤ T) (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hFc : ContinuousOn F (Icc 0 T)) (hRc : Continuous R)
    (hF : ∀ s ∈ Icc 0 T, ‖F s‖ ≤ K * Real.exp (-c / s)) (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C)
    (k : ℕ) : ContinuousOn (fiter m F R k) (Icc 0 T) := by
  induction k with
  | zero => exact hFc
  | succ k ih =>
    refine continuousOn_gconv m hT (ih.mono Ioc_subset_Icc_self) hRc
      (a := K * ((‖m‖ * C * T) ^ k / k.factorial)) fun s hs => ?_
    refine (norm_fiter_le' m hK hC hc hF hR k hs).trans ?_
    have h1 := s10_exp_le c s hc hs.1
    have h0 : 0 ≤ (‖m‖ * C * T) ^ k / k.factorial :=
      div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg m.opNorm_nonneg hC) hT) _) (Nat.cast_nonneg _)
    calc K * Real.exp (-c / s) * ((‖m‖ * C * T) ^ k / k.factorial)
        ≤ K * 1 * ((‖m‖ * C * T) ^ k / k.factorial) := by gcongr
      _ = _ := by ring

variable [CompleteSpace 𝒜]

theorem summable_fiter (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hF : ∀ s ∈ Icc 0 T, ‖F s‖ ≤ K * Real.exp (-c / s)) (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Summable fun k => fiter m F R k t :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left _)
    fun k => norm_fiter_le' m hK hC hc hF hR k ht

omit [CompleteSpace 𝒜] in
/-- `‖X(t)‖ ≤ K e^{‖m‖CT} e^{-c/t}` for the solution of the forced equation. -/
theorem norm_fseries_le_exp (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hF : ∀ s ∈ Icc 0 T, ‖F s‖ ≤ K * Real.exp (-c / s)) (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖fseries m F R t‖ ≤ K * Real.exp (‖m‖ * C * T) * Real.exp (-c / t) := by
  have hE : Real.exp (‖m‖ * C * T) = ∑' k : ℕ, (‖m‖ * C * T) ^ k / k.factorial := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc ‖fseries m F R t‖
      ≤ ∑' k : ℕ, K * Real.exp (-c / t) * ((‖m‖ * C * T) ^ k / k.factorial) :=
        tsum_of_norm_bounded ((Real.summable_pow_div_factorial (‖m‖ * C * T)).mul_left
          (K * Real.exp (-c / t))).hasSum fun k => norm_fiter_le' m hK hC hc hF hR k ht
    _ = K * Real.exp (-c / t) * ∑' k : ℕ, (‖m‖ * C * T) ^ k / k.factorial := tsum_mul_left
    _ = K * Real.exp (‖m‖ * C * T) * Real.exp (-c / t) := by rw [hE]; ring

/-- **The forced Volterra equation** `X = F + X # R` on `[0, T]`. -/
theorem fseries_eq (hT : 0 ≤ T) (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hFc : ContinuousOn F (Icc 0 T)) (hRc : Continuous R)
    (hF : ∀ s ∈ Icc 0 T, ‖F s‖ ≤ K * Real.exp (-c / s)) (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    fseries m F R t = F t + conv m (fseries m F R) R t := by
  rw [fseries, (summable_fiter m hK hC hc hF hR ht).tsum_eq_zero_add]
  congr 1
  have key : HasSum (fun k => conv m (fiter m F R k) R t) (conv m (fseries m F R) R t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => ‖m‖ * (K * ((‖m‖ * C * T) ^ k / k.factorial)) * C) (fun k => ?_) ?_ ?_ ?_ ?_
    · rw [uIoc_of_le ht.1]
      have hcont : ContinuousOn (fun s => m (fiter m F R k (t - s)) (R s)) (Icc 0 t) :=
        (m.continuous.comp_continuousOn ((continuousOn_fiter m hT hK hC hc hFc hRc hF hR k).comp
          (continuous_const.sub continuous_id).continuousOn fun s hs =>
            show t - s ∈ Icc 0 T from ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩)).clm_apply hRc.continuousOn
      exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro k
      refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le ht.1] at hs
      have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have h1 := norm_fiter_le' m hK hC hc hF hR k hts
      have h1' : ‖fiter m F R k (t - s)‖ ≤ K * ((‖m‖ * C * T) ^ k / k.factorial) := by
        refine h1.trans ?_
        have he := s10_exp_le c (t - s) hc hts.1
        have h0 : 0 ≤ (‖m‖ * C * T) ^ k / k.factorial :=
          div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg m.opNorm_nonneg hC) hT) _)
            (Nat.cast_nonneg _)
        calc K * Real.exp (-c / (t - s)) * ((‖m‖ * C * T) ^ k / k.factorial)
            ≤ K * 1 * ((‖m‖ * C * T) ^ k / k.factorial) := by gcongr
          _ = _ := by ring
      calc ‖m (fiter m F R k (t - s)) (R s)‖
          ≤ ‖m‖ * ‖fiter m F R k (t - s)‖ * ‖R s‖ := m.le_opNorm₂ _ _
        _ ≤ ‖m‖ * (K * ((‖m‖ * C * T) ^ k / k.factorial)) * C :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1' m.opNorm_nonneg) (hR s hsT) (norm_nonneg _)
            (mul_nonneg m.opNorm_nonneg ((norm_nonneg _).trans h1'))
    · exact Eventually.of_forall fun s _ =>
        (((Real.summable_pow_div_factorial _).mul_left K).mul_left ‖m‖).mul_right C
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le ht.1] at hs
      have hts : t - s ∈ Icc 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      exact (m.flip (R s)).hasSum (summable_fiter m hK hC hc hF hR hts).hasSum
  exact key.tsum_eq

theorem continuousOn_fseries (hT : 0 ≤ T) (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hFc : ContinuousOn F (Icc 0 T)) (hRc : Continuous R)
    (hF : ∀ s ∈ Icc 0 T, ‖F s‖ ≤ K * Real.exp (-c / s)) (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C) :
    ContinuousOn (fseries m F R) (Icc 0 T) := by
  show ContinuousOn (fun t => ∑' k, fiter m F R k t) (Icc 0 T)
  refine continuousOn_tsum (f := fun (k : ℕ) (t : ℝ) => fiter m F R k t)
    (fun k => continuousOn_fiter m hT hK hC hc hFc hRc hF hR k)
    ((Real.summable_pow_div_factorial (‖m‖ * C * T)).mul_left K) fun k s hs => ?_
  refine (norm_fiter_le' m hK hC hc hF hR k hs).trans ?_
  have he := s10_exp_le c s hc hs.1
  have h0 : 0 ≤ (‖m‖ * C * T) ^ k / k.factorial :=
    div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg m.opNorm_nonneg hC) hT) _) (Nat.cast_nonneg _)
  calc K * Real.exp (-c / s) * ((‖m‖ * C * T) ^ k / k.factorial)
      ≤ K * 1 * ((‖m‖ * C * T) ^ k / k.factorial) := by gcongr
    _ = _ := by ring

end Forced

end Volterra

namespace Volterra

section Duhamel
variable {𝒜 ℬ : Type*} [NormedAddCommGroup 𝒜] [NormedSpace ℝ 𝒜] [CompleteSpace 𝒜]
  [NormedAddCommGroup ℬ] [NormedSpace ℝ ℬ]
  (m : 𝒜 →L[ℝ] 𝒜 →L[ℝ] 𝒜) (m' : ℬ →L[ℝ] 𝒜 →L[ℝ] 𝒜) (j : 𝒜 →L[ℝ] ℬ)

/-- **The parametrix correction (Levi/Duhamel).** Let `ℬ` be a space of singular kernels (e.g.
kernels with bounded `L¹` columns), `𝒜` the bounded continuous kernels, `j : 𝒜 → ℬ` the inclusion,
`m : 𝒜 × 𝒜 → 𝒜` and `m' : ℬ × 𝒜 → 𝒜` kernel composition, compatible (`m' (j a) b = m a b`). If
`E = Q + E # R` on `[0, T]` (the Duhamel formula for the true heat kernel `E` with parametrix `Q`
and error `R`), with `E, Q` bounded and continuous on `(0, T]`, then `E = Q + X` where `X` is the
Volterra solution of `X = Q # R + X # R`. -/
theorem eq_add_fseries_of_duhamel {Q E : ℝ → ℬ} {R : ℝ → 𝒜} {a b C T : ℝ}
    (hcompat : ∀ x y, m' (j x) y = m x y) (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hQc : ContinuousOn Q (Ioc 0 T)) (hEc : ContinuousOn E (Ioc 0 T)) (hRc : Continuous R)
    (hQ : ∀ s ∈ Icc 0 T, ‖Q s‖ ≤ a) (hE : ∀ s ∈ Icc 0 T, ‖E s‖ ≤ b)
    (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C)
    (heq : ∀ t ∈ Icc 0 T, E t = Q t + j (gconv m' E R t)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    E t = Q t + j (fseries m (gconv m' Q R) R t) := by
  set F := gconv m' Q R with hFdef
  set G := gconv m' E R with hGdef
  have hFc : ContinuousOn F (Icc 0 T) := continuousOn_gconv m' hT hQc hRc hQ
  have hGc : ContinuousOn G (Icc 0 T) := continuousOn_gconv m' hT hEc hRc hE
  have hFb : ∀ s ∈ Icc 0 T, ‖F s‖ ≤ (‖m'‖ * a * C * T) * Real.exp (-0 / s) := by
    intro s hs
    rw [neg_zero, zero_div, Real.exp_zero, mul_one]
    exact (norm_gconv_le m' ha hQ hR hs).trans
      (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (mul_nonneg m'.opNorm_nonneg ha) hC))
  have hGb : ∀ s ∈ Icc 0 T, ‖G s‖ ≤ ‖m'‖ * b * C * T := fun s hs =>
    (norm_gconv_le m' hb hE hR hs).trans
      (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (mul_nonneg m'.opNorm_nonneg hb) hC))
  have hK : 0 ≤ ‖m'‖ * a * C * T :=
    mul_nonneg (mul_nonneg (mul_nonneg m'.opNorm_nonneg ha) hC) hT
  have hXc : ContinuousOn (fseries m F R) (Icc 0 T) :=
    continuousOn_fseries m hT hK hC le_rfl hFc hRc hFb hR
  have hXb : ∀ s ∈ Icc 0 T, ‖fseries m F R s‖ ≤ (‖m'‖ * a * C * T) * Real.exp (‖m‖ * C * T) := by
    intro s hs
    have h := norm_fseries_le_exp m hK hC le_rfl hFb hR hs
    rwa [neg_zero, zero_div, Real.exp_zero, mul_one] at h
  -- integrability of the convolution integrands
  have hint : ∀ {Y : ℝ → 𝒜} {y : ℝ}, ContinuousOn Y (Icc 0 T) → (∀ s ∈ Icc 0 T, ‖Y s‖ ≤ y) →
      ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => m (Y (t - s)) (R s)) volume 0 t :=
    fun hYc hY t ht => intervalIntegrable_gconv m (hYc.mono Ioc_subset_Icc_self) hRc hY hR ht
  -- `G = F + G # R`
  have hG : ∀ t ∈ Icc 0 T, G t = F t + gconv m G R t := by
    intro t ht
    have hpt : ∀ s ∈ uIcc 0 t, m' (E (t - s)) (R s) = m' (Q (t - s)) (R s) + m (G (t - s)) (R s) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      rw [heq (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩, map_add,
        add_apply, hcompat]
    rw [hGdef, gconv, intervalIntegral.integral_congr hpt, intervalIntegral.integral_add
      (intervalIntegrable_gconv m' hQc hRc hQ hR ht) (hint hGc hGb t ht)]
    rfl
  -- `X = F + X # R`
  have hX : ∀ t ∈ Icc 0 T, fseries m F R t = F t + gconv m (fseries m F R) R t := fun t ht =>
    fseries_eq m hT hK hC le_rfl hFc hRc hFb hR ht
  -- `Δ = G - X` solves the homogeneous equation
  have hΔ : ∀ t ∈ Icc 0 T, (G - fseries m F R) t = gconv m (G - fseries m F R) R t := by
    intro t ht
    have h1 : gconv m (G - fseries m F R) R t = gconv m G R t - gconv m (fseries m F R) R t := by
      rw [gconv, gconv, gconv, ← intervalIntegral.integral_sub (hint hGc hGb t ht)
        (hint hXc hXb t ht)]
      simp only [Pi.sub_apply, map_sub, sub_apply]
    rw [h1, Pi.sub_apply, hG t ht, hX t ht]
    abel
  have hΔb : ∀ s ∈ Icc 0 T, ‖(G - fseries m F R) s‖ ≤ ‖m'‖ * b * C * T + (‖m'‖ * a * C * T) *
      Real.exp (‖m‖ * C * T) := fun s hs =>
    (norm_sub_le _ _).trans (add_le_add (hGb s hs) (hXb s hs))
  have h0 := eq_zero_of_eq_gconv m hC hΔb hR hΔ ht
  rw [Pi.sub_apply, sub_eq_zero] at h0
  rw [heq t ht]
  exact congrArg (fun z => Q t + j z) h0

/-- **The parametrix error is exponentially small**: under the hypotheses of
`eq_add_fseries_of_duhamel` and `‖R s‖ ≤ C e^{-c/s}`,
`‖E t - Q t‖ ≤ ‖j‖ ‖m'‖ a C T e^{‖m‖ C T} e^{-c/t}`. -/
theorem norm_sub_le_exp_of_duhamel {Q E : ℝ → ℬ} {R : ℝ → 𝒜} {a b C c T : ℝ}
    (hcompat : ∀ x y, m' (j x) y = m x y) (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hc : 0 ≤ c) (hQc : ContinuousOn Q (Ioc 0 T)) (hEc : ContinuousOn E (Ioc 0 T))
    (hRc : Continuous R) (hQ : ∀ s ∈ Icc 0 T, ‖Q s‖ ≤ a) (hE : ∀ s ∈ Icc 0 T, ‖E s‖ ≤ b)
    (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C * Real.exp (-c / s))
    (heq : ∀ t ∈ Icc 0 T, E t = Q t + j (gconv m' E R t)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖E t - Q t‖ ≤ ‖j‖ * (‖m'‖ * a * C * T) * Real.exp (‖m‖ * C * T) * Real.exp (-c / t) := by
  have hR' : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C := fun s hs => (hR s hs).trans
    (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hs.1)))
  rw [eq_add_fseries_of_duhamel m m' j hcompat hT ha hb hC hQc hEc hRc hQ hE hR' heq ht,
    add_sub_cancel_left]
  have hFb : ∀ s ∈ Icc 0 T, ‖gconv m' Q R s‖ ≤ (‖m'‖ * a * C * T) * Real.exp (-c / s) := by
    intro s hs
    rw [gconv]
    have hpt : ∀ u ∈ Ioc (0 : ℝ) s, ‖m' (Q (s - u)) (R u)‖ ≤ ‖m'‖ * a * C * Real.exp (-c / s) := by
      intro u hu
      have h1 := hQ (s - u) ⟨by linarith [hu.2], by linarith [hu.1, hs.2]⟩
      have h2 := hR u ⟨hu.1.le, hu.2.trans hs.2⟩
      have hw : Real.exp (-c / u) ≤ Real.exp (-c / s) := by
        rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hc hu.1 hu.2
      calc ‖m' (Q (s - u)) (R u)‖ ≤ ‖m'‖ * ‖Q (s - u)‖ * ‖R u‖ := m'.le_opNorm₂ _ _
        _ ≤ ‖m'‖ * a * (C * Real.exp (-c / u)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 m'.opNorm_nonneg) h2 (norm_nonneg _)
            (mul_nonneg m'.opNorm_nonneg ha)
        _ ≤ ‖m'‖ * a * (C * Real.exp (-c / s)) := by gcongr
        _ = ‖m'‖ * a * C * Real.exp (-c / s) := by ring
    have h := norm_integral_le_of_norm_le_const_ae (a := 0) (b := s)
      (C := ‖m'‖ * a * C * Real.exp (-c / s)) (f := fun u => m' (Q (s - u)) (R u))
      (Eventually.of_forall fun u hu => by rw [uIoc_of_le hs.1] at hu; exact hpt u hu)
    rw [sub_zero, abs_of_nonneg hs.1] at h
    refine h.trans ?_
    have hE0 : 0 ≤ ‖m'‖ * a * C * Real.exp (-c / s) :=
      mul_nonneg (mul_nonneg (mul_nonneg m'.opNorm_nonneg ha) hC) (Real.exp_pos _).le
    calc ‖m'‖ * a * C * Real.exp (-c / s) * s ≤ ‖m'‖ * a * C * Real.exp (-c / s) * T :=
          mul_le_mul_of_nonneg_left hs.2 hE0
      _ = (‖m'‖ * a * C * T) * Real.exp (-c / s) := by ring
  have hK : 0 ≤ ‖m'‖ * a * C * T :=
    mul_nonneg (mul_nonneg (mul_nonneg m'.opNorm_nonneg ha) hC) hT
  calc ‖j (fseries m (gconv m' Q R) R t)‖ ≤ ‖j‖ * ‖fseries m (gconv m' Q R) R t‖ := j.le_opNorm _
    _ ≤ ‖j‖ * ((‖m'‖ * a * C * T) * Real.exp (‖m‖ * C * T) * Real.exp (-c / t)) :=
        mul_le_mul_of_nonneg_left (norm_fseries_le_exp m hK hC hc hFb hR' ht) (norm_nonneg _)
    _ = _ := by ring

end Duhamel

end Volterra

namespace Volterra
open scoped BoundedContinuousFunction

section KernelDuhamel
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  (c : G →L[ℝ] G →L[ℝ] G)

/-- **Duhamel/Levi correction for continuous kernels.** Singular kernels (heat kernels, parametrices)
are represented by their left-composition operators on continuous kernels,
`ℬ = (X × X →ᵇ G) →L (X × X →ᵇ G)`; a continuous kernel `a` acts by `kernelComp μ c a`. If the true
operator family `E` satisfies the Duhamel formula `E_t = Q_t + (E # R)_t` (as operators), then
`E_t - Q_t` is left composition with the continuous kernel `X_t`, the Volterra solution of
`X = Q # R + X # R`, and `‖X_t‖ ≤ ‖Q‖ C T e^{μ(X)‖c‖ C T} e^{-c'/t}` when `‖R_s‖ ≤ C e^{-c'/s}`. -/
theorem kernel_duhamel_eq
    {Q E : ℝ → (X × X →ᵇ G) →L[ℝ] (X × X →ᵇ G)} {R : ℝ → X × X →ᵇ G} {a b C T : ℝ}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hQc : ContinuousOn Q (Ioc 0 T)) (hEc : ContinuousOn E (Ioc 0 T)) (hRc : Continuous R)
    (hQ : ∀ s ∈ Icc 0 T, ‖Q s‖ ≤ a) (hE : ∀ s ∈ Icc 0 T, ‖E s‖ ≤ b)
    (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C)
    (heq : ∀ t ∈ Icc 0 T, E t = Q t + kernelComp μ c (gconv (ContinuousLinearMap.id ℝ _) E R t))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    E t = Q t + kernelComp μ c
      (fseries (kernelComp μ c) (gconv (ContinuousLinearMap.id ℝ _) Q R) R t) :=
  eq_add_fseries_of_duhamel (kernelComp μ c) (ContinuousLinearMap.id ℝ _) (kernelComp μ c)
    (fun _ _ => rfl) hT ha hb hC hQc hEc hRc hQ hE hR heq ht

theorem kernel_duhamel_norm_sub_le
    {Q E : ℝ → (X × X →ᵇ G) →L[ℝ] (X × X →ᵇ G)} {R : ℝ → X × X →ᵇ G} {a b C c' T : ℝ}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hc' : 0 ≤ c')
    (hQc : ContinuousOn Q (Ioc 0 T)) (hEc : ContinuousOn E (Ioc 0 T)) (hRc : Continuous R)
    (hQ : ∀ s ∈ Icc 0 T, ‖Q s‖ ≤ a) (hE : ∀ s ∈ Icc 0 T, ‖E s‖ ≤ b)
    (hR : ∀ s ∈ Icc 0 T, ‖R s‖ ≤ C * Real.exp (-c' / s))
    (heq : ∀ t ∈ Icc 0 T, E t = Q t + kernelComp μ c (gconv (ContinuousLinearMap.id ℝ _) E R t))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖E t - Q t‖ ≤ ‖kernelComp μ c‖ * (‖ContinuousLinearMap.id ℝ ((X × X →ᵇ G) →L[ℝ] (X × X →ᵇ G))‖ *
      a * C * T) * Real.exp (‖kernelComp μ c‖ * C * T) * Real.exp (-c' / t) :=
  norm_sub_le_exp_of_duhamel (kernelComp μ c) (ContinuousLinearMap.id ℝ _) (kernelComp μ c)
    (fun _ _ => rfl) hT ha hb hC hc' hQc hEc hRc hQ hE hR heq ht

end KernelDuhamel

end Volterra

end IndexTheory
