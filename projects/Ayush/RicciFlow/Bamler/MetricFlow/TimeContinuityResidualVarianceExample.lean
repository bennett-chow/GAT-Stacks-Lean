/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TimeContinuityResidualVariance
import RicciFlow.Bamler.MetricFlow.CollapseExample
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution
import Mathlib.Topology.UnitInterval
/-! # A fixture for Remark 4.10
The instantaneous-collapse flow on nonpositive times has unit-interval slices. Strictly
earlier kernels are point masses at `0`. Start the conjugate heat flow at time zero from
the two-point law `½ δ₀ + ½ δ₁`. Its slices have diameter at most one, so it satisfies the
integral Gaussian bound of journal Remark 4.10. Its variance is `0` before time zero and
positive at time zero.

The flow is zero-concentrated, so Theorem 4.9 and Remark 4.10 apply. The implication
(a)⇒(f) for this conjugate heat flow then shows that the flow is not continuous at time zero.
This checks that the hypothesis of the remark is satisfiable with nonconstant variance.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  unitInterval
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow

/-- Instantaneous collapse to `0` on nonpositive times, with unit-interval slices. -/
noncomputable abbrev unitCollapse : MetricFlow (Iic (0 : ℝ)) :=
  instantCollapse (Iic (0 : ℝ)) unitInterval 0

/-- The greatest time zero of the nonpositive time axis. -/
abbrev unitCollapseZero : Iic (0 : ℝ) := ⟨0, mem_Iic.mpr le_rfl⟩

/-- The two-point probability with mass one half at each endpoint of the unit interval. -/
noncomputable def unitTwoPoint : ProbabilityMeasure unitInterval :=
  ⟨(2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : unitInterval) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1, by
    constructor
    simp [ENNReal.inv_two_add_inv_two]⟩

/-- The fixture flow viewed on its whole time domain as a restriction. -/
noncomputable abbrev unitCollapseR : MetricFlow (Iic (0 : ℝ)) :=
  unitCollapse.restrict (subset_refl _)

/-- The conjugate heat flow with terminal law `unitTwoPoint` at time zero. -/
noncomputable def unitCollapseFlow₀ : unitCollapse.ConjugateHeatFlow :=
  conjugateHeatFlowOfTerminal unitCollapse unitCollapseZero (fun s => s.property) unitTwoPoint

/-- The same conjugate heat flow, on the whole time domain viewed as a restriction. -/
noncomputable def unitCollapseFlow : unitCollapseR.ConjugateHeatFlow :=
  ⟨fun t => unitCollapseFlow₀.probability t,
    fun s t hst => unitCollapseFlow₀.reproduction s t hst⟩

/-- The unit interval has diameter at most one. -/
theorem unitInterval_dist_le_one (x y : unitInterval) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]

/-- The two-point law has positive variance. -/
theorem unitTwoPoint_variance_ne_zero :
    metricVariance (unitTwoPoint : Measure unitInterval) unitTwoPoint ≠ 0 := by
  have h : edist (0 : unitInterval) 1 ≠ 0 := by
    intro h0
    have := congrArg Subtype.val (edist_eq_zero.mp h0)
    norm_num at this
  simp [unitTwoPoint, metricVariance, lintegral_add_measure, lintegral_smul_measure, h]

/-- Every slice of the fixture flow has finite variance. -/
theorem unitCollapseFlow₀_variance_ne_top (t : Iic (0 : ℝ)) :
    metricVariance (unitCollapseFlow₀.probability t : Measure unitInterval)
      (unitCollapseFlow₀.probability t) ≠ ∞ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc
    _ ≤ ∫⁻ _ : unitInterval, ∫⁻ _ : unitInterval, 1
        ∂(unitCollapseFlow₀.probability t : Measure unitInterval)
        ∂(unitCollapseFlow₀.probability t : Measure unitInterval) := by
      refine lintegral_mono fun x => lintegral_mono fun y => ?_
      apply pow_le_one₀ zero_le
      rw [edist_dist, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (unitInterval_dist_le_one x y)
    _ = 1 := by simp

/-- The fixture flow satisfies the integral Gaussian bound of journal Remark 4.10. -/
theorem unitCollapseFlow_hasGaussianIntegralBoundAt (t₀ : Iic (0 : ℝ)) :
    unitCollapseFlow.HasGaussianIntegralBoundAt t₀ :=
  unitCollapseFlow.hasGaussianIntegralBoundAt_of_bounded t₀ 1
    (Eventually.of_forall fun _ x y => unitInterval_dist_le_one x y)

/-- Before time zero the fixture flow is the point mass at `0`, so its variance vanishes. -/
theorem unitCollapseFlow₀_variance_of_neg (t : Iic (0 : ℝ)) (ht : t < unitCollapseZero) :
    metricVariance (unitCollapseFlow₀.probability t : Measure unitInterval)
      (unitCollapseFlow₀.probability t) = 0 := by
  have h : (unitCollapseFlow₀.probability t : Measure unitInterval) =
      Measure.dirac (0 : unitInterval) := by
    change unitCollapse.kernel t unitCollapseZero ht.le ∘ₘ
      (unitTwoPoint : Measure unitInterval) = Measure.dirac (0 : unitInterval)
    simp [collapseKernel, ne_of_lt ht]
  rw [h, metricVariance_dirac_dirac, edist_self]
  simp

/-- At time zero the fixture flow has positive variance. -/
theorem unitCollapseFlow₀_variance_zero_ne_zero :
    metricVariance (unitCollapseFlow₀.probability unitCollapseZero : Measure unitInterval)
      (unitCollapseFlow₀.probability unitCollapseZero) ≠ 0 := by
  have hterm := conjugateHeatFlowOfTerminal_terminal unitCollapse
    unitCollapseZero (fun s => s.property) unitTwoPoint
  change metricVariance ((conjugateHeatFlowOfTerminal unitCollapse unitCollapseZero
    (fun s => s.property) unitTwoPoint).probability unitCollapseZero : Measure unitInterval)
      ((conjugateHeatFlowOfTerminal unitCollapse unitCollapseZero (fun s => s.property)
        unitTwoPoint).probability unitCollapseZero) ≠ 0
  rw [hterm]
  exact unitTwoPoint_variance_ne_zero

/-- The variance of the fixture flow is not continuous at time zero. -/
theorem unitCollapseFlow₀_not_continuousAt_variance :
    ¬ ContinuousAt (fun t => (metricVariance
      (unitCollapseFlow₀.probability t : Measure unitInterval)
      (unitCollapseFlow₀.probability t)).toReal) unitCollapseZero := by
  intro hc
  let u : ℕ → Iic (0 : ℝ) := fun n =>
    ⟨-(1 / ((n : ℝ) + 1)), by
      change -(1 / ((n : ℝ) + 1)) ≤ 0
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith⟩
  have hu : Tendsto u atTop (𝓝 unitCollapseZero) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0)
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := h.neg
    rwa [neg_zero] at h2
  have hlt (n : ℕ) : u n < unitCollapseZero := by
    change -(1 / ((n : ℝ) + 1)) < 0
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hlim := hc.tendsto.comp hu
  have hzero (n : ℕ) : (fun t => (metricVariance
      (unitCollapseFlow₀.probability t : Measure unitInterval)
      (unitCollapseFlow₀.probability t)).toReal) (u n) = 0 := by
    simp only [unitCollapseFlow₀_variance_of_neg (u n) (hlt n), ENNReal.toReal_zero]
  have hval := tendsto_nhds_unique (hlim.congr hzero) tendsto_const_nhds
  exact unitCollapseFlow₀_variance_zero_ne_zero
    (((ENNReal.toReal_eq_zero_iff _).mp hval).resolve_right
      (unitCollapseFlow₀_variance_ne_top unitCollapseZero))

/-- Consumer of journal Remark 4.10, (a)⇒(f): the zero-concentrated fixture flow is not
time-continuous at zero, as detected by the variance of a conjugate heat flow with an integral
Gaussian bound. -/
theorem unitCollapse_not_isTimeContinuousAt_zero :
    ¬ unitCollapse.IsTimeContinuousAt unitCollapseZero := by
  intro hc
  exact unitCollapseFlow₀_not_continuousAt_variance
    (hc.continuousAt_metricVariance_of_hasUniformVarianceTailsAt unitCollapse
      (instantCollapse_isHConcentrated _ _ _) unitCollapseZero (subset_refl _)
      (mem_Iic.mpr le_rfl) unitCollapseFlow unitCollapseFlow₀_variance_ne_top
      (unitCollapseFlow_hasGaussianIntegralBoundAt _).hasUniformVarianceTailsAt)

end Bamler.MetricFlow
