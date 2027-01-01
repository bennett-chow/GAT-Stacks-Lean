/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowAssembly
import RicciFlow.Analysis.Heat.SmoothKernelStatic

/-!
# The metric flow of a static metric, up to the gradient estimate

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36
for the constant family `g_t ≡ g` on a compact connected boundaryless manifold (a super Ricci
flow exactly when `Ric_g ≥ 0`).

Here the heat-kernel input of `smoothMetricFlow` is discharged by the proved spectral heat
kernel (`isReproducingDensity_staticHeatDensity`): the slices are `M` with the length metric of
`g`, and the kernels are the actual conjugate heat-kernel measures `H_g(t - s, x, ·) dg`.
The single remaining input is the `Φ`-gradient estimate of [7, Theorem 4.1] for these heat
evolutions, which for a static metric is the Bakry–Émery-type estimate under `Ric_g ≥ 0`; it is
not proved here and is an explicit hypothesis `hΦ`.
-/

open Set Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] borelOf

/-- **The static metric flow of journal Theorem 3.36, given the gradient estimate.** For a
metric `g` on a compact connected boundaryless manifold and any set of times `J`, the actual
static conjugate heat-kernel measures on the length-metric slices of `g` form a metric flow,
provided they satisfy the `Φ`-gradient estimate `hΦ` of [7, Theorem 4.1]. -/
def staticMetricFlow (g : SmoothRiemannianMetric I M) (J : Set ℝ)
    (hΦ : PhiGradientEstimate (fun _ => g) (staticHeatKernel g) J) : MetricFlow.{u} J :=
  smoothMetricFlow (fun _ => g) J (staticVolume g) (staticHeatDensity g)
    (isReproducingDensity_staticHeatDensity g J) hΦ

/-- The kernels of the static metric flow are the static conjugate heat-kernel measures. -/
theorem staticMetricFlow_kernel (g : SmoothRiemannianMetric I M) (J : Set ℝ)
    (hΦ : PhiGradientEstimate (fun _ => g) (staticHeatKernel g) J) (s t : J) (hst : s ≤ t) :
    (staticMetricFlow g J hΦ).kernel s t hst = staticHeatKernel g s t :=
  rfl

/-- Strictly earlier rows of the static metric flow are `H_g(t - s, x, ·) dg`. -/
theorem staticMetricFlow_kernel_apply (g : SmoothRiemannianMetric I M) (J : Set ℝ)
    (hΦ : PhiGradientEstimate (fun _ => g) (staticHeatKernel g) J) {s t : J} (hst : s < t)
    (x : M) (A : Set M) :
    (staticMetricFlow g J hΦ).kernel s t hst.le x A =
      ∫⁻ y in A, ENNReal.ofReal (heatKernel g ((t : ℝ) - s) x y)
        ∂riemannianVolumeMeasure I M g :=
  staticHeatKernel_apply g (Subtype.coe_lt_coe.mpr hst) x A

end Bamler.SmoothFlow

end
