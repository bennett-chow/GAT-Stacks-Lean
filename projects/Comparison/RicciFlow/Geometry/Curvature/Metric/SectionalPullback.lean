/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Metric.SectionalEinstein
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Cross

/-!
# Sectional curvature under cross-model metric pullback

Actual diffeomorphisms preserve the specified sectional-curvature constant.
The two manifolds may have different presentations of their real model spaces.
-/

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- Pointwise sectional curvature is natural under the actual cross-model pullback. -/
theorem Riemannian.sectionalCurvature_pullbackCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (x : M) (v w : TangentSpace I x) :
    Riemannian.sectionalCurvature (Diffeomorph.pullbackMetricCross g Φ) x v w =
      Riemannian.sectionalCurvature g (Φ x)
        (mfderiv I J Φ x v) (mfderiv I J Φ x w) := by
  rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div,
    Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div,
    Curvature.metricRm04Standard_pullbackCross]
  simp only [Diffeomorph.pullbackMetricCross_inner]

/-- Every specified sectional-curvature constant is preserved by an actual diffeomorphism. -/
theorem Curvature.sectionalCurvature_pullbackCross_eq
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (k : ℝ)
    (hK : ∀ x (v w : TangentSpace J x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = k) :
    ∀ x (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature (Diffeomorph.pullbackMetricCross g Φ) x v w = k := by
  apply (Curvature.sectionalCurvature_eq_iff_metricRm04StandardAt _ k).mpr
  intro x v w
  rw [Curvature.metricRm04Standard_pullbackCross,
    (Curvature.sectionalCurvature_eq_iff_metricRm04StandardAt g k).mp hK]
  simp only [Diffeomorph.pullbackMetricCross_inner]

/-- The same fixed curvature law holds before and after cross-model diffeomorphic pullback. -/
theorem Curvature.sectionalCurvature_pullbackCross_iff
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (k : ℝ) :
    (∀ x (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature (Diffeomorph.pullbackMetricCross g Φ) x v w = k) ↔
      ∀ x (v w : TangentSpace J x), LinearIndependent ℝ ![v, w] →
        Riemannian.sectionalCurvature g x v w = k := by
  constructor
  · intro hK
    have h := Curvature.sectionalCurvature_pullbackCross_eq
      (Diffeomorph.pullbackMetricCross g Φ) Φ.symm k hK
    rwa [Diffeomorph.pullbackMetricCross_trans, Φ.symm_trans_self,
      Diffeomorph.pullbackMetricCross_refl] at h
  · exact Curvature.sectionalCurvature_pullbackCross_eq g Φ k

end DifferentialGeometry.Geometry
