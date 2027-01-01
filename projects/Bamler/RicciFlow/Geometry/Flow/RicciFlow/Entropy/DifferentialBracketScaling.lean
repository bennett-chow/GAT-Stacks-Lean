/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! # Parabolic scaling of the differential Perelman bracket -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Simultaneously scaling the metric and backward time leaves the actual
Perelman bracket invariant. Local C2 regularity at the evaluation point
suffices; no flow, density, compactness, boundary or time-sign assumption
is needed. -/
theorem perelmanDifferentialBracket_scaleMetric
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    perelmanDifferentialBracket (scaleMetric c hc g) (c * τ) f x =
      perelmanDifferentialBracket g τ f x := by
  have hgrad := (gradientFun_contMDiffAt_one g hf).mdifferentiableAt (by norm_num)
  have hlap : laplacian (LeviCivita (scaleMetric c hc g)) (scaleMetric c hc g) f x =
      c⁻¹ * laplacian (LeviCivita g) g f x := by
    simp only [LeviCivita_eq_leviCivitaConnectionOfMetric, lcConn_scaleMetric]
    exact laplacian_scaleMetric c hc _ _ hgrad
  simp only [perelmanDifferentialBracket, hlap,
    normGradSqFun_scaleMetric, metricScalarAt_scaleMetric]
  field_simp [hc.ne']

end DifferentialGeometry.PDE.RicciFlow.Entropy
