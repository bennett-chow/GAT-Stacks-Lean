/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianParameterTransfer
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianProfileLimits

/-!
# Sharp action bound from actual Gaussian laws and vanishing fiber errors

The parameter-integrated transfer and actual weak Gaussian profile
limits yield an eventual action bound with leading coefficient one,
a fixed longitudinal boundary cost, and an L/R^2 transverse cost.
All profile scales are fixed before the source limit. Geometric
producers of the fiber error estimate and its vanishing remain external
to this conditional assembly theorem.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus
/-- Vanishing signed fiber errors and Gaussian laws give the sharp eventual action bound. -/
theorem eventually_gaussian_action_le_of_pair_law
    {J : Type*} {l : Filter J} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Z : (i : J) → Ω i → ℝ × ℝ} (hZ : ∀ i, Measurable (Z i))
    (hlaw : Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun i => (⟨(μ i).map (Z i), inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))) l
      (𝓝 (⟨volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)),
        isProbabilityMeasure_gaussianPlaneDensity⟩ : ProbabilityMeasure (ℝ × ℝ))))
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    (ha1 : (∫ x, a x) = 1) (hb1 : (∫ x, b x) = 1)
    {L R W : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (hW : 0 ≤ W)
    {f φ : (i : J) → Ω i → ℝ} {e : J → ℝ → ℝ}
    (hf : ∀ i, Integrable (f i) (μ i))
    (hφ : ∀ i, AEStronglyMeasurable (φ i) (μ i))
    (hφW : ∀ i x, |φ i x| ≤ W)
    (he : ∀ i, Integrable (e i) (volume.restrict (Set.Ioc 0 L)))
    (he0 : Tendsto (fun i => ∫ s in (0 : ℝ)..L, e i s) l (𝓝 0))
    (herr : ∀ i, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 L),
      |(∫ x, gaussianPlaneProfile a (rescaledDensity b R) s (Z i x) * f i x ∂μ i) -
        (∫ x, gaussianPlaneProfile a (rescaledDensity b R) s (Z i x) ∂μ i) +
        (∫ x, φ i x * ((1 / 2 : ℝ) *
          planeSecondSum (gaussianPlaneProfile a (rescaledDensity b R) s) (Z i x)) ∂μ i)| ≤
        e i s) :
    ∀ ε > 0, ∀ᶠ i in l,
      (∫ s in (0 : ℝ)..L, ∫ x,
        gaussianPlaneProfile a (rescaledDensity b R) s (Z i x) * f i x ∂μ i) ≤
        L + W * (∫ x, |deriv a x|) +
          W * L / (2 * R ^ 2) * (∫ y, |deriv (deriv b) y|) + ε := by
  let bR := rescaledDensity b R
  let ρ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  let M : J → ℝ := fun i =>
    ∫ x, (∫ s in (0 : ℝ)..L, gaussianPlaneProfile a bR s (Z i x)) ∂μ i
  let C : J → ℝ := fun i =>
    ∫ x, |∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a bR s) (Z i x)| ∂μ i
  let E : J → ℝ := fun i => ∫ s in (0 : ℝ)..L, e i s
  let A : J → ℝ := fun i => ∫ s in (0 : ℝ)..L,
    ∫ x, gaussianPlaneProfile a bR s (Z i x) * f i x ∂μ i
  have hbR := contDiff_rescaledDensity hb R
  have hcbR := hasCompactSupport_rescaledDensity hcb hR
  have hρ : ∀ᵐ s ∂ρ, s ∈ Set.Icc 0 L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ⟨hs.1.le, hs.2⟩
  have hbound (i : J) : A i ≤ M i + E i + W / 2 * C i := by
    have ht := abs_gaussian_action_transfer_after_parameter_integration
      ha hbR hca hcbR isCompact_Icc hρ (hZ i) (hf i) (hφ i) (hφW i) (he i) (herr i)
    have hP : Integrable (fun p : ℝ × Ω i => gaussianPlaneProfile a bR p.1 (Z i p.2))
        (ρ.prod (μ i)) := by
      simpa only [mul_one] using integrable_gaussianPlaneProfile_mul_source_prod
        ha hbR hca hcbR isCompact_Icc hρ (hZ i) (integrable_const (μ := μ i) (1 : ℝ))
    have hswap := integral_integral_swap
      (f := fun s x => gaussianPlaneProfile a bR s (Z i x)) hP
    rw [hswap] at ht
    have ht' : |A i - M i| ≤ E i + W / 2 * C i := by
      simpa only [A, M, E, C, intervalIntegral.integral_of_le hL] using ht
    have hh := (le_abs_self (A i - M i)).trans ht'
    linarith
  have hlim := gaussian_profile_limits_of_pair_law hZ hlaw ha hb hca hcb han hbn ha1 hb1 hL hR
  let c := ∫ z,
    |∫ s in (0 : ℝ)..L, planeSecondSum (gaussianPlaneProfile a bR s) z|
    ∂volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))
  have hsum : Tendsto (fun i => M i + E i + W / 2 * C i) l (𝓝 (L + W / 2 * c)) := by
    simpa only [add_zero] using (hlim.1.add he0).add (hlim.2.1.const_mul (W / 2))
  have hc : L + W / 2 * c ≤
      L + W * (∫ x, |deriv a x|) + W * L / (2 * R ^ 2) *
        (∫ y, |deriv (deriv b) y|) := by
    have h := mul_le_mul_of_nonneg_left hlim.2.2 (div_nonneg hW (by norm_num : (0 : ℝ) ≤ 2))
    change W / 2 * c ≤ _ at h
    convert add_le_add (le_refl L) h using 1
    ring
  intro ε hε
  filter_upwards [hsum.eventually_le_const (lt_add_of_pos_right _ hε)] with i hi
  exact (hbound i).trans (hi.trans (add_le_add hc (le_refl ε)))
end AnalyticMMP.TerminalMetric
