/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # The actual scalar-potential heat equation under a fixed local pullback -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The actual backward adjoint heat equation transports through a fixed local
diffeomorphism, with the actual pulled metric, scalar curvature and within-time
derivative. The family may already be in backward time. -/
theorem hasDerivWithinAt_scalar_heat_localPull
    (g : ℝ → SmoothRiemannianMetric I N) (Φ : M → N)
    (hΦ : IsLocalDiffeomorph I I ∞ Φ) (u : ℝ → N → ℝ)
    {J : Set ℝ} {t : ℝ} (x : M) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hPDE : HasDerivWithinAt (fun s => u s (Φ x))
      (laplacian (LeviCivita (g t)) (g t) (u t) (Φ x) -
        metricScalarAt (g t) (Φ x) * u t (Φ x)) J t) :
    HasDerivWithinAt (fun s => u s (Φ x))
      (laplacian (LeviCivita (localPullMetric (g t) Φ hΦ))
        (localPullMetric (g t) Φ hΦ) (u t ∘ Φ) x -
        metricScalarAt (localPullMetric (g t) Φ hΦ) x * u t (Φ x)) J t := by
  rw [laplacian_localPull_of_contMDiffOn (g t) Φ hΦ isOpen_univ
    hu.contMDiffOn x (mem_univ _), metricScalarAt_localPull]
  exact hPDE

end RicciFlow.Geometry.Operator
