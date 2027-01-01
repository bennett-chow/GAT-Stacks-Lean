/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Coverage.WeightedFlow
import Mathlib.MeasureTheory.Measure.Prod

/-! Integrating a nonnegative spatial cost along complete smooth flow trajectories. -/

noncomputable section

open Bundle Manifold Set Function MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Integral.Measure

open Analysis.ODE Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Volume Jacobian of the time-t map of the smooth autonomous flow. -/
def flowVolumeJacobian (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (t : ℝ) (x : M) : ℝ :=
  riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (curveAtDiffeomorph X X.contMDiff hc t)) x

/-- Joint measurability in time and initial point of the smooth flow's volume Jacobian. -/
theorem measurable_uncurry_flowVolumeJacobian (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X) :
    Measurable (uncurry (flowVolumeJacobian g X hc)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro x
    exact continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_riemannianVolumeDensity_curveAt g X hc t x).continuousAt
  · intro t
    exact (riemannianVolumeDensity_contMDiff g
      (Diffeomorph.pullbackMetric g (curveAtDiffeomorph X X.contMDiff hc t))).continuous.measurable

/-- Integrating the trajectory cost with its Jacobian on the initial set costs
at most the integral of the same function on a region containing every image.
The time interval has length one. -/
theorem lintegral_flowVolumeJacobian_mul_le (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    {S D : Set M} (hS : MeasurableSet S)
    (hflow : ∀ t ∈ Ioc (0 : ℝ) 1, (curveAtDiffeomorph X X.contMDiff hc t) '' S ⊆ D)
    {cost : M → ℝ≥0∞} (hcost : Measurable cost) :
    (∫⁻ x in S, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (flowVolumeJacobian g X hc t x) *
      cost (curveAt X hc x t) ∂volume ∂riemannianVolumeMeasure I M g) ≤
      ∫⁻ x in D, cost x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hJ := measurable_uncurry_flowVolumeJacobian g X hc
  have hF : Measurable (fun p : ℝ × M => curveAt X hc p.2 p.1) :=
    (contMDiff_curveAt X X.contMDiff hc).continuous.measurable
  have hswap : Measurable (Prod.swap : M × ℝ → ℝ × M) := measurable_swap
  have hJ' : Measurable (fun p : M × ℝ => flowVolumeJacobian g X hc p.2 p.1) :=
    hJ.comp hswap
  have hF' : Measurable (fun p : M × ℝ => curveAt X hc p.1 p.2) := hF.comp hswap
  have hm : Measurable (fun p : M × ℝ => ENNReal.ofReal (flowVolumeJacobian g X hc p.2 p.1) *
      cost (curveAt X hc p.1 p.2)) :=
    hJ'.ennreal_ofReal.mul (hcost.comp hF')
  calc
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in S, ENNReal.ofReal (flowVolumeJacobian g X hc t x) *
        cost (curveAt X hc x t) ∂μ ∂volume := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ∫⁻ x in D, cost x ∂μ ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (setLIntegral_mul_diffeomorph_volumeDensity g
        (curveAtDiffeomorph X X.contMDiff hc t) hS hcost).le.trans
          (lintegral_mono_set (hflow t ht))
    _ = _ := by simp [μ, Real.volume_Ioc]

end DifferentialGeometry.Integral.Measure
