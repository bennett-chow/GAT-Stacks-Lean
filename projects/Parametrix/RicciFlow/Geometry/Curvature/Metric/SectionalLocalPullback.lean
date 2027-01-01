/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Metric.SectionalEinstein
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Specified sectional curvature under actual local metric pullback -/

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Curvature

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- The actual local curvature numerator transfers every fixed sectional constant both ways. -/
theorem sectionalCurvature_localPullMetric_iff (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π) (hsurj : Function.Surjective π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (k : ℝ) :
    (∀ x (v w : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature (localPullMetric g π hπ) x v w = k) ↔
    ∀ y (v w : TangentSpace 𝓘(ℝ, E) y), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g y v w = k := by
  rw [Curvature.sectionalCurvature_eq_iff_metricRm04StandardAt,
    Curvature.sectionalCurvature_eq_iff_metricRm04StandardAt]
  constructor
  · intro h y v w
    obtain ⟨x, rfl⟩ := hsurj y
    let D := hπ.mfderivToContinuousLinearEquiv (by decide) x
    have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π x (D.symm v) = v := D.apply_symm_apply v
    have hw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) π x (D.symm w) = w := D.apply_symm_apply w
    have hx := h x (D.symm v) (D.symm w)
    rw [Curvature.metricRm04StandardAt_localPullMetric] at hx
    simp only [localPullMetric_inner, hv, hw] at hx
    exact hx
  · intro h x v w
    rw [Curvature.metricRm04StandardAt_localPullMetric, h]
    simp only [localPullMetric_inner]

end DifferentialGeometry.Geometry.Curvature
