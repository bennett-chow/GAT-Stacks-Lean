/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.GaussianMoment
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Euclidean heat Gaussian as a reference probability for potential tests

The mass and second moment use the finite-dimensional Gaussian integral and
Peng Lu's normalized entropy moment calculation. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace BryantBlueprint
open RicciFlow.Analysis.Integration
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private abbrev gaussC (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ℝ := (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)

private abbrev gaussWeight (v : E) : ℝ := gaussC E * Real.exp (-‖v‖^2/4)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem weight_pos (v : E) : 0 < gaussWeight v := by
  unfold gaussWeight gaussC
  positivity

private theorem integrable_weight : Integrable (gaussWeight (E := E)) := by
  have hh := (integrable_gaussian (E := E) (by norm_num : (0 : ℝ) < 1/4)).const_mul (gaussC E)
  change Integrable (fun v : E => gaussC E * Real.exp (-‖v‖^2/4))
  simpa only [show ∀ v : E, -‖v‖ ^ 2 / 4 = -(1 / 4 : ℝ) * ‖v‖ ^ 2 from
    fun v => by ring] using hh

private theorem integral_weight : (∫ v : E, gaussWeight v) = 1 := by
  simp only [gaussWeight,integral_const_mul,gaussC]
  simp_rw [show ∀ v : E, -‖v‖^2/4 = -(1/4 : ℝ)*‖v‖^2 from fun _ => by ring]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num),
    show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring, ← Real.rpow_add (by positivity)]
  simp [neg_div]

/-- The Euclidean heat measure at unit time with generator the Laplacian. -/
def euclideanHeatProbability (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ProbabilityMeasure E :=
  ⟨volume.withDensity (fun v => ENNReal.ofReal (gaussWeight v)), ⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_weight (Eventually.of_forall
        fun v => (weight_pos v).le),integral_weight,ENNReal.ofReal_one]⟩⟩

/-- Integrals against the Euclidean heat law have their usual Gaussian density. -/
theorem integral_euclideanHeatProbability (f : E → ℝ) :
    (∫ v, f v ∂euclideanHeatProbability E) =
      (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ v : E, Real.exp (-‖v‖^2/4) * f v := by
  change (∫ v, f v ∂volume.withDensity (fun v => ENNReal.ofReal (gaussWeight v))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold gaussWeight; fun_prop)
    (Eventually.of_forall fun v => ENNReal.ofReal_lt_top),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [ENNReal.toReal_ofReal (weight_pos v).le,smul_eq_mul]
  exact mul_assoc ..

/-- Integrability and exact mean of the limiting Perelman potential on the tangent space. -/
theorem euclideanHeatProbability_mean_potential :
    Integrable (fun v : E => ‖v‖^2/4) (euclideanHeatProbability E).toMeasure ∧
      (∫ v : E, ‖v‖^2/4 ∂euclideanHeatProbability E) = (Module.finrank ℝ E : ℝ)/2 := by
  obtain ⟨hi,he⟩ := normalized_gaussian_entropy_integral (E := E)
  constructor
  · change Integrable _ (volume.withDensity fun v => ENNReal.ofReal (gaussWeight v))
    rw [integrable_withDensity_iff_integrable_smul' (by unfold gaussWeight; fun_prop)
      (Eventually.of_forall fun v => ENNReal.ofReal_lt_top)]
    apply hi.congr
    filter_upwards [] with v
    rw [ENNReal.toReal_ofReal (weight_pos v).le,smul_eq_mul]
    unfold gaussWeight gaussC
    ring
  · rw [integral_euclideanHeatProbability,← integral_const_mul,← he]
    apply integral_congr_ae
    filter_upwards [] with v
    ring

/-- Any bounded continuous test of the limiting potential is recovered on increasing
Euclidean balls, with heat density. -/
theorem gaussian_closedBall_test_tendsto (ψ : ℝ → ℝ) (hc : Continuous ψ) {C : ℝ}
    (hb : ∀ t, |ψ t| ≤ C) :
    Tendsto (fun R : ℝ => gaussC E * ∫ v : E in Metric.closedBall 0 R,
      Real.exp (-‖v‖^2/4) * ψ (‖v‖^2/4)) atTop
        (𝓝 (∫ v : E, ψ (‖v‖^2/4) ∂euclideanHeatProbability E)) := by
  let f (v : E) := Real.exp (-‖v‖^2/4) * ψ (‖v‖^2/4)
  have hfun : Continuous f := by unfold f; fun_prop
  have hi : Integrable f := by
    have hg := (integrable_gaussian (E := E) (by norm_num : (0 : ℝ) < 1/4)).mul_const C
    apply hg.mono' hfun.aestronglyMeasurable
    filter_upwards [] with v
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    rw [show -‖v‖^2/4 = -(1/4 : ℝ)*‖v‖^2 by ring]
    exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le
  have ht : Tendsto (fun R : ℝ => ∫ v : E, (Metric.closedBall 0 R).indicator f v)
      atTop (𝓝 (∫ v : E, f v)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun v : E => ‖f v‖)
    · exact Eventually.of_forall fun R => hi.aestronglyMeasurable.indicator measurableSet_closedBall
    · exact Eventually.of_forall fun R => Eventually.of_forall fun v =>
        norm_indicator_le_norm_self _ _
    · exact hi.norm
    · exact Eventually.of_forall (fun v => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop ‖v‖] with R hR
        exact (Set.indicator_of_mem (by simpa only [Metric.mem_closedBall, dist_zero_right]
          using hR) f).symm))
  rw [integral_euclideanHeatProbability]
  simpa only [integral_indicator measurableSet_closedBall] using ht.const_mul (gaussC E)

end BryantBlueprint
