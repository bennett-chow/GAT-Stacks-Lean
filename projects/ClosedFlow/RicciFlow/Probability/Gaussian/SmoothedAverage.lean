/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.SmoothedLaw
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual normalized averaging for a Gaussian-smoothed signed law

The density is the same density as `gaussianSmoothedLaw`. Its normalized
weights define an actual probability measure at each real value. Jensen and
integration against the actual signed law give the averaging estimate needed
by the lower-exponent geometric transfer in Bamler's Theorem 11.1.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace ProbabilityTheory

variable {X : Type*}

/-- The actual noise density at `z`, conditional only on the original input `y`. -/
def gaussianNoiseDensity (h : X → ℝ) (ε z : ℝ) (y : X) : ℝ :=
  gaussianPDFReal 0 1 ((z - h y) / ε) / ε

/-- Positive dilation makes every noise density strictly positive. -/
theorem gaussianNoiseDensity_pos {h : X → ℝ} {ε : ℝ} (hε : 0 < ε) (z : ℝ) (y : X) :
    0 < gaussianNoiseDensity h ε z y :=
  div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) hε

/-- Each actual noise density is integrable over its real output coordinate. -/
theorem integrable_gaussianNoiseDensity {h : X → ℝ} {ε : ℝ} (hε : 0 < ε) (y : X) :
    Integrable (fun z => gaussianNoiseDensity h ε z y) :=
  (((integrable_gaussianPDFReal 0 1).comp_div hε.ne').comp_sub_right (h y)).div_const ε

/-- Each actual positive-scale noise density has total mass one. -/
theorem integral_gaussianNoiseDensity {h : X → ℝ} {ε : ℝ} (hε : 0 < ε) (y : X) :
    (∫ z, gaussianNoiseDensity h ε z y) = 1 := by
  unfold gaussianNoiseDensity
  rw [integral_div, integral_sub_right_eq_self (fun z : ℝ => gaussianPDFReal 0 1 (z / ε)) (h y),
    Measure.integral_comp_div, integral_gaussianPDFReal_eq_one 0 one_ne_zero,
    smul_eq_mul, mul_one, abs_of_pos hε, div_self hε.ne']

private theorem continuous_noise [TopologicalSpace X] {h : X → ℝ} {ε : ℝ}
    (hh : Continuous h) (z : ℝ) :
    Continuous (gaussianNoiseDensity h ε z) :=
  ((continuous_gaussianPDFReal 0 1).comp ((continuous_const.sub hh).div_const ε)).div_const ε

variable [MeasurableSpace X]

/-- The actual normalized probability weights use the SAME mixture density. -/
def gaussianSmoothedPosterior (μ : Measure X) (h : X → ℝ) (ε z : ℝ) : Measure X :=
  μ.withDensity (fun y => ENNReal.ofReal
    (gaussianNoiseDensity h ε z y / gaussianSmoothedDensity μ h ε z))

/-- The actual normalized weighted average of signed data. -/
def gaussianSmoothedAverage (μ : Measure X) (h : X → ℝ) (ε : ℝ) (C : X → ℝ) (z : ℝ) : ℝ :=
  (∫ y, gaussianNoiseDensity h ε z y * C y ∂μ) / gaussianSmoothedDensity μ h ε z

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {h : X → ℝ} {ε : ℝ}

/-- The normalization is proved from the actual Gaussian mixture integral. -/
theorem isProbabilityMeasure_gaussianSmoothedPosterior (hh : Continuous h) (hε : 0 < ε)
    (z : ℝ) : IsProbabilityMeasure (gaussianSmoothedPosterior μ h ε z) := by
  have hr := gaussianSmoothedDensity_pos (μ := μ) hh hε z
  have hc : Continuous (fun y => gaussianNoiseDensity h ε z y / gaussianSmoothedDensity μ h ε z) :=
    (continuous_noise hh z).div_const _
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  constructor
  rw [gaussianSmoothedPosterior, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun y => (div_pos (gaussianNoiseDensity_pos hε z y) hr).le),
    integral_div]
  change ENNReal.ofReal (gaussianSmoothedDensity μ h ε z / gaussianSmoothedDensity μ h ε z) = 1
  rw [div_self hr.ne', ENNReal.ofReal_one]

/-- The quotient average is the integral under the actual normalized measure. -/
theorem integral_gaussianSmoothedPosterior (hh : Continuous h) (hε : 0 < ε)
    (C : X → ℝ) (z : ℝ) :
    (∫ y, C y ∂gaussianSmoothedPosterior μ h ε z) = gaussianSmoothedAverage μ h ε C z := by
  have hr := gaussianSmoothedDensity_pos (μ := μ) hh hε z
  have hc := (continuous_noise (ε := ε) hh z).div_const (gaussianSmoothedDensity μ h ε z)
  rw [gaussianSmoothedPosterior,
    integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) C]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (gaussianNoiseDensity_pos hε z _).le hr.le),
    smul_eq_mul, div_mul_eq_mul_div]
  exact integral_div _ _

/-- A continuous signed input gives a continuous actual normalized average. -/
theorem continuous_gaussianSmoothedAverage (hh : Continuous h) (hε : 0 < ε)
    {C : X → ℝ} (hC : Continuous C) : Continuous (gaussianSmoothedAverage μ h ε C) := by
  have hi : Continuous (fun z => ∫ y, gaussianNoiseDensity h ε z y * C y ∂μ) := by
    rw [← continuousOn_univ]
    apply continuousOn_integral_of_compact_support isCompact_univ
    · exact ((((continuous_gaussianPDFReal 0 1).comp
        ((continuous_fst.sub (hh.comp continuous_snd)).div_const ε)).div_const ε).mul
          (hC.comp continuous_snd)).continuousOn
    · exact fun _ _ _ hy => (hy (mem_univ _)).elim
  exact hi.div (continuous_gaussianSmoothedDensity hh)
    (fun z => (gaussianSmoothedDensity_pos hh hε z).ne')

/-- Probability averaging preserves every uniform norm bound on the original input. -/
theorem norm_gaussianSmoothedAverage_le (hh : Continuous h) (hε : 0 < ε)
    {C : X → ℝ} {B : ℝ} (hB : ∀ y, ‖C y‖ ≤ B) (z : ℝ) :
    ‖gaussianSmoothedAverage μ h ε C z‖ ≤ B := by
  let := isProbabilityMeasure_gaussianSmoothedPosterior (μ := μ) hh hε z
  rw [← integral_gaussianSmoothedPosterior hh hε C z]
  simpa using norm_integral_le_of_norm_le_const
    (μ := gaussianSmoothedPosterior μ h ε z) (Eventually.of_forall hB)

/-- Signed constants are preserved pointwise by the actual average. -/
theorem gaussianSmoothedAverage_const (hh : Continuous h) (hε : 0 < ε) (c z : ℝ) :
    gaussianSmoothedAverage μ h ε (fun _ => c) z = c := by
  let := isProbabilityMeasure_gaussianSmoothedPosterior (μ := μ) hh hε z
  rw [← integral_gaussianSmoothedPosterior hh hε (fun _ => c) z]
  simp

/-- Compact input supplies actual integrability under the SAME smoothed law. -/
theorem integrable_gaussianSmoothedAverage (hh : Continuous h) (hε : 0 < ε)
    {C : X → ℝ} (hC : Continuous C) :
    Integrable (gaussianSmoothedAverage μ h ε C) (gaussianSmoothedLaw μ h ε) := by
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hC.norm.continuousOn
  have hb (y : X) : ‖C y‖ ≤ B := hB (mem_image_of_mem (fun y => ‖C y‖) (mem_univ y))
  exact memLp_one_iff_integrable.mp (MemLp.of_bound
    (continuous_gaussianSmoothedAverage hh hε hC).aestronglyMeasurable B
    (Eventually.of_forall (norm_gaussianSmoothedAverage_le hh hε hb)))

/-- Jensen at every actual normalized noise weight, including the endpoint p=1. -/
theorem gaussianSmoothedAverage_rpow_le (hh : Continuous h) (hε : 0 < ε)
    {C : X → ℝ} (hC : Continuous C) (hC0 : ∀ y, 0 ≤ C y) {p : ℝ} (hp : 1 ≤ p)
    (z : ℝ) :
    gaussianSmoothedAverage μ h ε C z ^ p ≤
      gaussianSmoothedAverage μ h ε (fun y => C y ^ p) z := by
  let := isProbabilityMeasure_gaussianSmoothedPosterior (μ := μ) hh hε z
  have hc := Real.continuous_rpow_const (zero_le_one.trans hp)
  have hi := hC.integrable_of_hasCompactSupport
    (μ := gaussianSmoothedPosterior μ h ε z) (HasCompactSupport.of_compactSpace _)
  have hpi := (hc.comp hC).integrable_of_hasCompactSupport
    (μ := gaussianSmoothedPosterior μ h ε z) (HasCompactSupport.of_compactSpace _)
  simpa only [Function.comp_def, integral_gaussianSmoothedPosterior hh hε] using
    (convexOn_rpow hp).map_integral_le hc.continuousOn isClosed_Ici
      (Eventually.of_forall hC0) hi hpi

private theorem integrable_noise_mul (hh : Continuous h) (hε : 0 < ε)
    {C : X → ℝ} (hC : Continuous C) :
    Integrable (fun q : ℝ × X => gaussianNoiseDensity h ε q.1 q.2 * C q.2)
      (volume.prod μ) := by
  have hm : Measurable (fun q : ℝ × X => gaussianNoiseDensity h ε q.1 q.2 * C q.2) :=
    ((((continuous_gaussianPDFReal 0 1).measurable.comp
      ((measurable_fst.sub (hh.measurable.comp measurable_snd)).div_const ε)).div_const ε).mul
        (hC.measurable.comp measurable_snd))
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall
    (fun y => (integrable_gaussianNoiseDensity hε y).mul_const (C y)), ?_⟩
  have he (y : X) : (∫ z, ‖gaussianNoiseDensity h ε z y * C y‖) = ‖C y‖ := by
    calc
      _ = ∫ z, gaussianNoiseDensity h ε z y * ‖C y‖ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (gaussianNoiseDensity_pos hε z y)]
      _ = _ := by rw [integral_mul_const, integral_gaussianNoiseDensity hε, one_mul]
  simp_rw [he]
  exact hC.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [T2Space X]

/-- The actual signed product-pushforward law has EXACTLY the proved mixture density. -/
theorem gaussianSmoothedLaw_eq_withDensity (hh : Continuous h) (hε : 0 < ε) :
    gaussianSmoothedLaw μ h ε = volume.withDensity
      (fun z => ENNReal.ofReal (gaussianSmoothedDensity μ h ε z)) := by
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [gaussianSmoothedLaw_Ioc hh hε, withDensity_apply _ measurableSet_Ioc,
    intervalIntegral.integral_of_le hab.le]
  exact ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      ((continuous_gaussianSmoothedDensity hh).intervalIntegrable a b))
    (Eventually.of_forall fun z => (gaussianSmoothedDensity_pos hh hε z).le)

/-- Integrating the actual normalized average against the SAME signed law recovers
its original signed expectation. Integrability is supplied by compact continuous data. -/
theorem integral_gaussianSmoothedAverage (hh : Continuous h) (hε : 0 < ε)
    {C : X → ℝ} (hC : Continuous C) :
    (∫ z, gaussianSmoothedAverage μ h ε C z ∂gaussianSmoothedLaw μ h ε) = ∫ y, C y ∂μ := by
  rw [gaussianSmoothedLaw_eq_withDensity hh hε,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_gaussianSmoothedDensity hh).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    (∫ z, (ENNReal.ofReal (gaussianSmoothedDensity μ h ε z)).toReal •
        gaussianSmoothedAverage μ h ε C z) =
        ∫ z, ∫ y, gaussianNoiseDensity h ε z y * C y ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [ENNReal.toReal_ofReal (gaussianSmoothedDensity_pos hh hε z).le,
        smul_eq_mul, gaussianSmoothedAverage]
      field_simp [(gaussianSmoothedDensity_pos hh hε z).ne']
    _ = ∫ y, (∫ z, gaussianNoiseDensity h ε z y * C y) ∂μ :=
      integral_integral_swap (integrable_noise_mul hh hε hC)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [integral_mul_const, integral_gaussianNoiseDensity hε, one_mul]

end ProbabilityTheory
