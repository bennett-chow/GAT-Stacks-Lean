/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Explicit global Gaussian-plane profiles

The translated product divided by the variance-two Gaussian density is
globally smooth in time. At each fixed translation its plane support is compact.
Composition with arbitrary measurable source coordinates is integrable for any
finite source measure. Smooth source coordinates give manifold smoothness.
The Gaussian density and the probability weight are normalized explicitly.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace AnalyticMMP.TerminalMetric

/-- A translated product profile divided by the variance-two Gaussian plane density. -/
def gaussianPlaneProfile (a b : ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  (4 * Real.pi) * a (z.1 - s) * b z.2 * Real.exp ((z.1 ^ 2 + z.2 ^ 2) / 4)

/-- Nonnegative one-dimensional profiles give a nonnegative plane profile. -/
theorem gaussianPlaneProfile_nonneg
    {a b : ℝ → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (s : ℝ) (z : ℝ × ℝ) : 0 ≤ gaussianPlaneProfile a b s z := by
  exact mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (ha _)) (hb _))
      (Real.exp_pos _).le

/-- The plane profile is jointly smooth in translation and coordinates. -/
theorem contDiff_gaussianPlaneProfile
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => gaussianPlaneProfile a b p.1 p.2) := by
  unfold gaussianPlaneProfile
  fun_prop

/-- Each fixed translation has compact plane support. -/
theorem hasCompactSupport_gaussianPlaneProfile
    {a b : ℝ → ℝ} (ha : HasCompactSupport a) (hb : HasCompactSupport b) (s : ℝ) :
    HasCompactSupport (gaussianPlaneProfile a b s) := by
  have hat : HasCompactSupport (fun x => a (x - s)) :=
    ha.comp_homeomorph (Homeomorph.subRight s)
  apply HasCompactSupport.intro (hat.prod hb)
  intro z hz
  have hz' : z.1 ∉ tsupport (fun x => a (x - s)) ∨ z.2 ∉ tsupport b := by
    simpa only [Set.mem_prod, not_and_or] using hz
  rcases hz' with hx | hy
  · have hx0 := image_eq_zero_of_notMem_tsupport hx
    simp only [gaussianPlaneProfile, hx0, mul_zero, zero_mul]
  · have hy0 := image_eq_zero_of_notMem_tsupport hy
    simp only [gaussianPlaneProfile, hy0, mul_zero, zero_mul]

/-- Bounded plane support gives integrability after arbitrary measurable coordinate composition. -/
theorem integrable_gaussianPlaneProfile_comp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {F : X → ℝ × ℝ} (hF : Measurable F) (s : ℝ) :
    Integrable (fun x => gaussianPlaneProfile a b s (F x)) μ := by
  have hc : Continuous (gaussianPlaneProfile a b s) :=
    (contDiff_gaussianPlaneProfile ha hb).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := (hasCompactSupport_gaussianPlaneProfile hca hcb s).exists_bound_of_continuous hc
  exact (integrable_const C).mono' (hc.measurable.comp hF).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => hC (F x)))
end AnalyticMMP.TerminalMetric
open scoped Manifold ContDiff
namespace AnalyticMMP.TerminalMetric
/-- Smooth source coordinates give a globally smooth time-dependent profile. -/
theorem contMDiff_gaussianPlaneProfile_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {F : M → ℝ × ℝ} (hF : ContMDiff I 𝓘(ℝ, ℝ × ℝ) ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => gaussianPlaneProfile a b p.1 (F p.2)) := by
  exact (contDiff_gaussianPlaneProfile ha hb).contMDiff.comp
    (contMDiff_fst.prodMk_space (hF.comp contMDiff_snd))
end AnalyticMMP.TerminalMetric
noncomputable section
namespace AnalyticMMP.TerminalMetric
/-- The centered Gaussian plane density with variance two in each coordinate. -/
def gaussianPlaneDensity (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 4) / (4 * Real.pi)

/-- The Gaussian plane density is everywhere positive. -/
theorem gaussianPlaneDensity_pos (z : ℝ × ℝ) : 0 < gaussianPlaneDensity z :=
  div_pos (Real.exp_pos _) (mul_pos (by norm_num) Real.pi_pos)

/-- Multiplying by the Gaussian density recovers the unweighted product profile. -/
theorem gaussianPlaneProfile_mul_density
    (a b : ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    gaussianPlaneProfile a b s z * gaussianPlaneDensity z = a (z.1 - s) * b z.2 := by
  simp only [gaussianPlaneProfile, gaussianPlaneDensity, neg_div, Real.exp_neg]
  field_simp

/-- The plane density agrees with the two standard variance-two Gaussian factors. -/
theorem gaussianPlaneDensity_eq_product (z : ℝ × ℝ) :
    gaussianPlaneDensity z =
      ProbabilityTheory.gaussianPDFReal 0 2 z.1 * ProbabilityTheory.gaussianPDFReal 0 2 z.2 := by
  have hs : Real.sqrt (4 * Real.pi) ^ 2 = 4 * Real.pi :=
    Real.sq_sqrt (mul_nonneg (by norm_num) Real.pi_pos.le)
  have hsn : Real.sqrt (4 * Real.pi) ≠ 0 := by positivity
  simp only [gaussianPlaneDensity, ProbabilityTheory.gaussianPDFReal, NNReal.coe_ofNat,
    sub_zero]
  norm_num only
  rw [show 2 * Real.pi * 2 = 4 * Real.pi by ring]
  rw [show -(z.1 ^ 2 + z.2 ^ 2) / 4 = -z.1 ^ 2 / 4 + -z.2 ^ 2 / 4 by ring,
    Real.exp_add]
  field_simp
  nlinarith [hs]
end AnalyticMMP.TerminalMetric
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace AnalyticMMP.TerminalMetric

/-- The explicit Gaussian plane density defines a probability measure. -/
theorem isProbabilityMeasure_gaussianPlaneDensity :
    IsProbabilityMeasure
      (volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))) := by
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [gaussianPlaneDensity_eq_product,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 2 _)]
  rw [Measure.volume_eq_prod,
    lintegral_prod_mul (measurable_gaussianPDFReal 0 2).ennreal_ofReal.aemeasurable
      (measurable_gaussianPDFReal 0 2).ennreal_ofReal.aemeasurable,
    lintegral_gaussianPDFReal_eq_one 0 (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul]

/-- Probability profile factors give a probability weight on the Gaussian plane. -/
theorem lintegral_gaussianPlaneProfile_eq_one
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ y, 0 ≤ b y)
    (ha1 : (∫⁻ x, ENNReal.ofReal (a x)) = 1)
    (hb1 : (∫⁻ y, ENNReal.ofReal (b y)) = 1) (s : ℝ) :
    (∫⁻ z, ENNReal.ofReal (gaussianPlaneProfile a b s z)
      ∂volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z))) = 1 := by
  have hg : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)) := by
    unfold gaussianPlaneDensity
    fun_prop
  have hw : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneProfile a b s z)) :=
    ((contDiff_gaussianPlaneProfile ha hb).continuous.comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hw]
  simp only [Pi.mul_apply]
  have hprod (z : ℝ × ℝ) :
      ENNReal.ofReal (gaussianPlaneDensity z) *
        ENNReal.ofReal (gaussianPlaneProfile a b s z) =
      ENNReal.ofReal (a (z.1 - s)) * ENNReal.ofReal (b z.2) := by
    rw [mul_comm, ← ENNReal.ofReal_mul (gaussianPlaneProfile_nonneg han hbn s z),
      gaussianPlaneProfile_mul_density, ENNReal.ofReal_mul (han _)]
  simp_rw [hprod]
  have hma : Measurable (fun x => ENNReal.ofReal (a (x - s))) :=
    (ha.continuous.comp (continuous_id.sub (continuous_const (y := s)))).measurable.ennreal_ofReal
  rw [Measure.volume_eq_prod, lintegral_prod_mul hma.aemeasurable
    hb.continuous.measurable.ennreal_ofReal.aemeasurable]
  have hat : (∫⁻ x : ℝ, ENNReal.ofReal (a (x - s))) = 1 := by
    rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (a x)) s]
    exact ha1
  rw [hat, hb1, one_mul]
end AnalyticMMP.TerminalMetric

