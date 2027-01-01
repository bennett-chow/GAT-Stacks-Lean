/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.SmoothKernelStatic
import DifferentialGeometry.Analysis.Heat.Smoothing.Scalar.HeatFlow

/-!
# Positive-time smoothing of the static heat semigroup

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 3.7:
for a static metric `g` on a compact boundaryless manifold, the heat evolution
`x ↦ ∫ φ dν_{x,t;s} = ∫ H_g(t - s, x, y) φ(y) dg(y)` of bounded data is smooth at positive
times.

This file identifies integrals against the static conjugate heat-kernel measures
`staticHeatKernel g s t` with DifferentialGeometry's spectral heat flow `scalarHeatFlow`, and
transfers that flow's proved regularity:
- `integral_staticHeatKernel`: `∫ φ dν_{x,t;s} = ∫ H_g(t - s, x, y) φ(y) dg(y)` for `s < t`;
- `integral_staticHeatKernel_eq_scalarHeatFlow`: for continuous `φ` this is
  `scalarHeatFlow g φ (t - s) x`;
- `contMDiff_integral_staticHeatKernel`: the evolution is smooth in `x` at positive times.

Joint smoothness in `(r, x)` and the heat equation for the `Φ`-evolution are derived from the
same identification in `RicciFlow.Bamler.MetricFlow.SmoothFlowPhiCoordinate`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

/-- Integrals against the static conjugate heat-kernel measures are integrals against the heat
kernel density and the Riemannian volume. -/
theorem integral_staticHeatKernel (g : SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
    (φ : M → ℝ) (x : M) :
    ∫ y, φ y ∂staticHeatKernel g s t x =
      ∫ y, heatKernel g (t - s) x y * φ y ∂riemannianVolumeMeasure I M g := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hc : Continuous fun q : M × M => heatKernel g (t - s) q.1 q.2 :=
    continuous_heatKernel_uncurry g hτ
  have hm : Measurable
      (Function.uncurry fun x y => ENNReal.ofReal (staticHeatDensity g x t y s)) :=
    measurable_uncurry_ofReal hc.measurable
  have hk1 : staticHeatKernel g s t = densityKernel (staticVolume g s)
      (fun x y => staticHeatDensity g x t y s) := by
    rw [staticHeatKernel, timeKernel_of_lt _ _ hst]
  have hk : staticHeatKernel g s t x = (staticVolume g s).withDensity
      (fun y => ENNReal.ofReal (staticHeatDensity g x t y s)) := by
    rw [hk1, densityKernel]
    exact Kernel.withDensity_apply _ hm x
  have hrow : Measurable fun y => ENNReal.ofReal (staticHeatDensity g x t y s) :=
    hm.of_uncurry_left
  rw [hk, integral_withDensity_eq_integral_toReal_smul hrow
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (ENNReal.ofReal (heatKernel g (t - s) x y)).toReal • φ y = heatKernel g (t - s) x y * φ y
  rw [ENNReal.toReal_ofReal (heatKernel_nonneg g hτ x y), smul_eq_mul]

/-- A continuous function as an element of `L²` of the Riemannian volume. -/
def continuousToL2 (g : SmoothRiemannianMetric I M) {φ : M → ℝ} (hφ : Continuous φ) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  haveI := borelSpace_borelOf M
  haveI := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  (hφ.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)).toLp φ

/-- For continuous data, the static heat evolution is DifferentialGeometry's spectral heat
flow. -/
theorem integral_staticHeatKernel_eq_scalarHeatFlow (g : SmoothRiemannianMetric I M)
    {s t : ℝ} (hst : s < t) {φ : M → ℝ} (hφ : Continuous φ) (x : M) :
    ∫ y, φ y ∂staticHeatKernel g s t x = scalarHeatFlow g (continuousToL2 g hφ) (t - s) x := by
  have := borelSpace_borelOf M
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  rw [integral_staticHeatKernel g hst, ← integral_heatKernel_mul_eq_scalarHeatFlow g _
    (sub_pos.mpr hst) x]
  refine integral_congr_ae ?_
  filter_upwards [(hφ.memLp_of_hasCompactSupport (μ := riemannianVolumeMeasure I M g)
    (HasCompactSupport.of_compactSpace φ)).coeFn_toLp] with y hy
  rw [continuousToL2, hy]

/-- **Positive-time smoothing.** For continuous data and `s < t`, the static heat evolution
`x ↦ ∫ φ dν_{x,t;s}` is smooth. -/
theorem contMDiff_integral_staticHeatKernel (g : SmoothRiemannianMetric I M) {s t : ℝ}
    (hst : s < t) {φ : M → ℝ} (hφ : Continuous φ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => ∫ y, φ y ∂staticHeatKernel g s t x := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  have heq : (fun x => ∫ y, φ y ∂staticHeatKernel g s t x) =
      fun x => scalarHeatFlow g (continuousToL2 g hφ) (t - s) x :=
    funext (integral_staticHeatKernel_eq_scalarHeatFlow g hst hφ)
  rw [heq]
  exact scalarHeatFlow_slice_contMDiff g _ (a := (t - s) / 2) (b := t - s + 1)
    (by linarith) (by linarith) ⟨by linarith, by linarith⟩

end RicciFlow.Analysis.Heat.SmoothKernel

end
