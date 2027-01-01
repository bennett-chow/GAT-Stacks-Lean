/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.MeasureTheory.QuadraticCorrectionFubini

/-! # Localized fixed-input energy time quotients -/
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace MeasureTheory

private lemma compact_weight_bound {η : ℝ → ℝ} (hc : Continuous η)
    (hs : HasCompactSupport η) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖η t‖ ≤ B := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ tsupport η
  · exact (hB t ht).trans (le_max_right _ _)
  · simp only [image_eq_zero_of_notMem_tsupport ht, norm_zero]
    exact le_max_left _ _

private lemma weighted_L1 {η : ℝ → ℝ} (hc : Continuous η) {B : ℝ}
    (hB : ∀ t, ‖η t‖ ≤ B) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    Integrable (fun t => η t * f t) volume ∧
      (∫ t, ‖η t * f t‖) ≤ B * ‖f‖ := by
  have hm := hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have hb (t : ℝ) : ‖η t * f t‖ ≤ B * ‖f t‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB t) (norm_nonneg _)
  have hi := ((L1.integrable_coeFn f).norm.const_mul B).mono' hm
    (Eventually.of_forall hb)
  refine ⟨hi, ?_⟩
  calc
    (∫ t, ‖η t * f t‖) ≤ ∫ t, B * ‖f t‖ :=
      integral_mono hi.norm ((L1.integrable_coeFn f).norm.const_mul B) hb
    _ = B * ‖f‖ := by rw [integral_const_mul, ← L1.norm_eq_integral_norm]

private lemma support_shift_mem {η : ℝ → ℝ} (hs : HasCompactSupport η)
    {lo hi : ℝ} (hsub : tsupport η ⊆ Ioo lo hi) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ t ∈ tsupport η, t + h ∈ Icc lo hi := by
  apply hs.eventually_forall_of_forall_eventually
  intro t ht
  have hp := hsub ht
  have hh : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), t), p.2 + p.1 ∈ Ioo lo hi :=
    (continuous_snd.add continuous_fst).continuousAt.eventually
      (by simpa only [Pi.add_apply, add_zero] using isOpen_Ioo.eventually_mem hp)
  exact hh.mono (fun _ h => ⟨h.1.le, h.2.le⟩)

/-- The localized fixed-input quotient converges strongly in L1 from both time directions. -/
theorem localized_quadratic_time_quotient
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    (E F : ℝ × X → ℝ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hzero : ∀ t, F (t, 0) = 0)
    (hbound : ∀ t x y, |F (t, x) - F (t, y)| ≤
      C * (‖x‖ + ‖y‖) * dist x y)
    {lo hi : ℝ}
    (hFTC : ∀ (a b : ℝ), a ∈ Icc lo hi → b ∈ Icc lo hi → ∀ x : X,
      E (b, x) - E (a, x) = ∫ r in a..b, F (r, x))
    (η : ℝ → ℝ) (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo lo hi) (u : Lp X 2 (volume : Measure ℝ)) :
    (∀ᶠ h : ℝ in 𝓝[≠] 0,
      Integrable (fun t => η t * ((E (t + h, u t) - E (t, u t)) / h)) volume) ∧
    Tendsto (fun h : ℝ => ∫ t,
      ‖η t * ((E (t + h, u t) - E (t, u t)) / h - F (t, u t))‖)
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨Q, ⟨_hQc, hQa, _hQb, hQavg, hQI⟩, _hQu⟩ :=
    exists_unique_integrated_shifted_quadratic_superposition F hF hC hzero hbound
  obtain ⟨B, _hB0, hB⟩ := compact_weight_bound hη hηc
  let A : ℝ → Lp ℝ 1 (volume : Measure ℝ) := fun h => h⁻¹ • ∫ r in (0 : ℝ)..h, Q (r, u)
  have hAa (h : ℝ) : A h =ᵐ[volume] fun t => h⁻¹ * ∫ r in (0 : ℝ)..h, F (t + r, u t) := by
    filter_upwards [Lp.coeFn_smul h⁻¹ (∫ r in (0 : ℝ)..h, Q (r, u)), (hQI u 0 h).2]
      with t hs hi
    rw [show A h t = h⁻¹ * (∫ r in (0 : ℝ)..h, Q (r, u)) t from hs, hi]
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ t ∈ tsupport η, t + h ∈ Icc lo hi :=
    (support_shift_mem hηc hηs).filter_mono nhdsWithin_le_nhds
  have he (h : ℝ) (hh : ∀ t ∈ tsupport η, t + h ∈ Icc lo hi) :
      (fun t => η t * ((E (t + h, u t) - E (t, u t)) / h)) =ᵐ[volume]
        fun t => η t * A h t := by
    filter_upwards [hAa h] with t hAt
    by_cases ht : t ∈ tsupport η
    · have h₀ : t ∈ Icc lo hi := ⟨(hηs ht).1.le, (hηs ht).2.le⟩
      have hFTC' : E (t + h, u t) - E (t, u t) =
          ∫ r in (0 : ℝ)..h, F (t + r, u t) := by
        rw [intervalIntegral.integral_comp_add_left (fun r => F (r, u t)) t]
        simpa only [add_zero] using hFTC t (t + h) h₀ (hh t ht) (u t)
      rw [hFTC', hAt, div_eq_mul_inv]
      ring
    · simp only [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  have herror (h : ℝ) (hh : ∀ t ∈ tsupport η, t + h ∈ Icc lo hi) :
      (fun t => η t * ((E (t + h, u t) - E (t, u t)) / h - F (t, u t))) =ᵐ[volume]
        fun t => η t * (A h - Q (0, u)) t := by
    filter_upwards [he h hh, hQa 0 u, Lp.coeFn_sub (A h) (Q (0, u))] with t he hq hd
    simp only [add_zero] at hq
    rw [hd, Pi.sub_apply, mul_sub, mul_sub, ← hq, he]
  refine ⟨hsmall.mono (fun h hh => (weighted_L1 hη hB (A h)).1.congr (he h hh).symm), ?_⟩
  have hnorm : Tendsto (fun h => ‖A h - Q (0, u)‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hQavg u).sub_const (Q (0, u))).norm
  have hlim : Tendsto (fun h => B * ‖A h - Q (0, u)‖) (𝓝[≠] 0) (𝓝 (B * 0)) :=
    tendsto_const_nhds.mul hnorm
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _)))
    (hsmall.mono (fun h hh => ?_)) hlim
  have heq := integral_congr_ae ((herror h hh).fun_comp norm)
  simp only [Function.comp_apply] at heq
  rw [heq]
  exact (weighted_L1 hη hB (A h - Q (0, u))).2

end MeasureTheory
