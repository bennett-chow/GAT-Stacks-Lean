/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.ActualTraceSource
import RicciFlow.Analysis.Entropy.SlicePerelmanWeighted

/-! # A trace upper bound gives a density Laplacian lower bound -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An upper bound for the actual trace gives a lower bound for the density
Laplacian. Only a scalar-curvature lower bound is needed in this algebraic step. -/
theorem density_laplacian_lower_of_trace_upper
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ y, 0 < u y)
    {τ : ℝ} (hτ : 0 < τ) (x : M) {C K : ℝ}
    (hB : slicePerelmanTrace g u τ x ≤ C) (hR : -K ≤ metricScalarAt g x) :
    -(C + K) / 2 * u x ≤ laplacian (LeviCivita g) g u x := by
  have he := perelmanPotential_laplacian_density g hu hpos hτ (Module.finrank ℝ E) x
  have hQ := metric_inner_self_nonneg g x
    (gradientFun g (perelmanPotential (Module.finrank ℝ E) τ u) x)
  have hb := mul_le_mul_of_nonneg_right hB (hpos x).le
  have hr := mul_le_mul_of_nonneg_right hR (hpos x).le
  have hq := mul_nonneg hQ (hpos x).le
  dsimp only [slicePerelmanTrace] at hb
  dsimp only at he
  nlinarith only [he, hb, hr, hq]

end RicciFlow.Analysis.Entropy
