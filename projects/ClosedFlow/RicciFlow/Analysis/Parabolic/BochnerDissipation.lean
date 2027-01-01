/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.FamilyRegularity
import RicciFlow.Geometry.Curvature.Ricci.FamilyRegularity
import RicciFlow.Geometry.Metric.Family.Derivative

/-!
# Actual signed Bochner dissipation

This scalar field depends only on the metric and test. Its regularity does not
assume a heat equation, curvature sign, or heat-kernel existence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
/-- The actual signed Bochner dissipation; metric derivatives at the closed
slab endpoints are taken from within that same slab, with fixed tangent vectors. -/
def heatBochnerDissipation (g : ℝ → SmoothRiemannianMetric I M)
    (s t : ℝ) (u : ℝ → M → ℝ) (r : ℝ) (y : M) : ℝ :=
  2 * normSq0S (g r) y 2 (hessTensorAt (g r) (u r) y) +
    derivWithin (fun q => (g q).inner y (gradientFun (g r) (u r) y)
      (gradientFun (g r) (u r) y)) (Icc s t) r +
    2 * ricciTensor (g r) y (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y)

open RicciFlow.Geometry.Metric.Family
/-- Actual signed Bochner density, continuous (indeed smooth) through both
physical endpoints with one-sided metric differentiation. -/
theorem heatBochnerDissipation_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Icc s t ×ˢ univ))
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc s t ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (heatBochnerDissipation g s t u)) (Icc s t ×ˢ univ) := by
  have hJ := uniqueDiffOn_Icc hst
  exact (((contMDiffOn_const (c := (2 : ℝ))).mul
    (contMDiffOn_hessian_norm_sq g hJ hg hu)).add
    (contMDiffOn_metric_derivWithin_gradient_pairing g hJ hg hu)).add
      ((contMDiffOn_const (c := (2 : ℝ))).mul
        (contMDiffOn_ricci_gradient_pairing g hJ hg hu))

end RicciFlow.Analysis.Heat.Evolving
