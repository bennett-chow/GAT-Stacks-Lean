/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.RicciFlowSolution
import RicciFlow.Bamler.Regularity.CurvatureRadius
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pullback

/-! # The original two-sided radius under a change of spatial model

The metric on the copy is the pullback by a single time-independent diffeomorphism.
The observation times, intersected time window and extended supremum are unchanged.
-/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.VolumeDichotomy
variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

/-- Every individual admissible radius transfers in both directions. The
spatial ball uses the metric at its reference time even for curvature measured
at a different time. -/
theorem original_isCurvatureRadius_pullback_iff
    (g : ℝ → SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (D : RealTimeInterval) (x : M) (t r : ℝ) :
    IsCurvatureRadius (toSolutionOn (fun s => Diffeomorph.pullbackMetricCross (g s) Φ) D) x t r ↔
      IsCurvatureRadius (toSolutionOn g D) (Φ x) t r := by
  change (0 < r ∧ ∀ s ∈ D.carrier, |s - t| ≤ r ^ 2 → ∀ y : M,
    riemannianEDistOf (Diffeomorph.pullbackMetricCross (g t) Φ) x y < ENNReal.ofReal r →
    curvDerivNorm 0 (Diffeomorph.pullbackMetricCross (g s) Φ) y ≤ r⁻¹ ^ 2) ↔
    (0 < r ∧ ∀ s ∈ D.carrier, |s - t| ≤ r ^ 2 → ∀ y : N,
    riemannianEDistOf (g t) (Φ x) y < ENNReal.ofReal r → curvDerivNorm 0 (g s) y ≤ r⁻¹ ^ 2)
  simp only [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross,
    curvDerivNorm_pullbackMetricCross]
  constructor
  · rintro ⟨hr, bound⟩
    refine ⟨hr, fun s hs hst y => ?_⟩
    obtain ⟨w, rfl⟩ := Φ.surjective y
    exact bound s hs hst w
  · rintro ⟨hr, bound⟩
    exact ⟨hr, fun s hs hst y => bound s hs hst (Φ y)⟩

/-- The actual curvature radius, including the value infinity, agrees on the
two models on the exact original time domain. -/
theorem original_curvatureRadius_pullback
    (g : ℝ → SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (D : RealTimeInterval) (x : M) (t : ℝ) :
    curvatureRadius (toSolutionOn (fun s => Diffeomorph.pullbackMetricCross (g s) Φ) D) x t =
      curvatureRadius (toSolutionOn g D) (Φ x) t := by
  unfold curvatureRadius parabolicBoundRadius
  apply iSup_congr
  intro r
  change (⨆ (_ : IsCurvatureRadius
    (toSolutionOn (fun s => Diffeomorph.pullbackMetricCross (g s) Φ) D) x t r),
      ENNReal.ofReal r) =
    ⨆ (_ : IsCurvatureRadius (toSolutionOn g D) (Φ x) t r), ENNReal.ofReal r
  rw [propext (original_isCurvatureRadius_pullback_iff g Φ D x t r)]

end RicciFlow.VolumeDichotomy
