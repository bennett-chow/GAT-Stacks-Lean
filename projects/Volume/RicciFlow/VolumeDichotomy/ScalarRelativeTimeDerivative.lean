/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarDerivativeBounds

/-! Relative scalar time derivative from actual curvature derivatives.

The only evolution identity used is the native scalar equation. Its classical
reference is Chow--Knopf, The Ricci Flow: An Introduction, GSM77,
`tex/chapters/chapter2.tex`, equation `RF scalar evolution` and the derivation
following `R var vij again`. No moving spatial gauge is introduced.
-/
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

omit [I.Boundaryless] in
/-- Squared norm bounds follow from bounds on the actual intrinsic norm. -/
theorem curvDerivNormSq_le_sq_of_norm_le
    (g : SmoothRiemannianMetric I M) (p : ℕ) (x : M) {B : ℝ}
    (h : curvDerivNorm p g x ≤ B) : curvDerivNormSq p g x ≤ B^2 := by
  have hn : 0 ≤ curvDerivNormSq p g x := normSq0S_nonneg g x _ _
  have hr := Real.sq_sqrt hn
  have hroot : 0 ≤ Real.sqrt (curvDerivNormSq p g x) := Real.sqrt_nonneg _
  change Real.sqrt (curvDerivNormSq p g x) ≤ B at h
  nlinarith

/-- The scalar evolution equation bounds the true time derivative by the
zeroth and second intrinsic curvature derivative norms. -/
theorem abs_scalar_time_deriv_le_of_curvature_norm_bounds
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t B₀ B₂ : ℝ} (ht : t ∈ D.regular) (x : M)
    (hzero : curvDerivNorm 0 (S.base.metric t) x ≤ B₀)
    (hsecond : curvDerivNorm 2 (S.base.metric t) x ≤ B₂) :
    |deriv (fun s => S.scalar s x) t| ≤
      (Module.finrank ℝ E : ℝ)^6 * B₂ + 2 * (Module.finrank ℝ E : ℝ)^4 * B₀^2 := by
  have hB₂ : 0 ≤ B₂ := (Real.sqrt_nonneg _).trans hsecond
  have h := abs_deriv_scalar_le_of_curvature_jets S hS ht x
    (curvDerivNormSq_le_sq_of_norm_le _ 0 x hzero)
    (curvDerivNormSq_le_sq_of_norm_le _ 2 x hsecond)
  simpa only [Real.sqrt_sq hB₂] using h

/-- Shared relative curvature constants yield one shared relative scalar-time
constant, at every regular point and without a scalar lower cutoff. -/
theorem abs_scalar_time_deriv_le_relative_curvature
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t C₀ C₂ : ℝ} (ht : t ∈ D.regular) (x : M)
    (hzero : curvDerivNorm 0 (S.base.metric t) x ≤ C₀ * S.scalar t x)
    (hsecond : curvDerivNorm 2 (S.base.metric t) x ≤ C₂ * (S.scalar t x) ^ 2) :
    |deriv (fun s => S.scalar s x) t| ≤
      ((Module.finrank ℝ E : ℝ)^6 * C₂ + 2 * (Module.finrank ℝ E : ℝ)^4 * C₀^2) *
        (S.scalar t x) ^ 2 := by
  have h := abs_scalar_time_deriv_le_of_curvature_norm_bounds S hS ht x hzero hsecond
  convert h using 1; ring
end RicciFlow.VolumeDichotomy
