/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.LinearIsometryBall
import RicciFlow.Geometry.Metric.RadialLocalMetric

/-! # Actual symmetries and nested restrictions of local radial realizations

Only literal original-profile realization is an input. The actual diffeomorphism
and its derivative produce the metric and potential preservation laws.
-/

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.Geometry
open Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every actual local radial realization is preserved by the genuine
fixed orthogonal diffeomorphism and its actual manifold derivative. -/
theorem radialLocalMetric_ballDiffeomorph (A : ℝ → ℝ) (R : ℝ) :
    let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) U),
      (∀ (x : U) (v w : TangentSpace 𝓘(ℝ, E) x),
        g.inner x v w = radialOriginBilinearField A (x : E) v w) →
      ∀ (L : E ≃ₗᵢ[ℝ] E) (x : U) (v w : TangentSpace 𝓘(ℝ, E) x),
        g.inner (L.ballDiffeomorph R x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.ballDiffeomorph R) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.ballDiffeomorph R) x w) = g.inner x v w := by
  intro U g hg L x v w
  rw [L.mfderiv_ballDiffeomorph R x]
  rw [hg, hg]
  change radialOriginBilinearField A (L (x : E)) (L v) (L w) =
    radialOriginBilinearField A (x : E) v w
  exact radialOriginBilinearField_linearIsometry L.toLinearIsometry A (x : E) v w

/-- Actual bundled potential invariance under each fixed rotation. -/
theorem radialLocalPotential_ballDiffeomorph (B : ℝ → ℝ) (R : ℝ) :
    let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    ∀ (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯),
      (∀ x : U, f x = B (‖(x : E)‖ ^ 2)) → ∀ L : E ≃ₗᵢ[ℝ] E,
      f.comp (L.ballDiffeomorph R).toContMDiffMap = f := by
  intro U f hf L
  ext x
  change f (L.ballDiffeomorph R x) = f x
  rw [hf, hf, L.ballDiffeomorph_apply, L.norm_map]

/-- Two local metrics realizing the same original Gram field agree under
actual nested-open-set restriction, even if constructed independently. -/
theorem radialLocalMetric_restrictOpenOfSubset [FiniteDimensional ℝ E]
    (A : ℝ → ℝ) {r R : ℝ} (h : r ≤ R) :
    let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let V : TopologicalSpace.Opens E := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (k : SmoothRiemannianMetric 𝓘(ℝ, E) V),
      (∀ (x : U) (v w : TangentSpace 𝓘(ℝ, E) x),
        g.inner x v w = radialOriginBilinearField A (x : E) v w) →
      (∀ (x : V) (v w : TangentSpace 𝓘(ℝ, E) x),
        k.inner x v w = radialOriginBilinearField A (x : E) v w) →
      g.restrictOpenOfSubset (Metric.ball_subset_ball h) = k := by
  intro U V g k hg hk
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  erw [SmoothRiemannianMetric.restrictSubset_inner, hg, hk]

/-- The original potential values also commute with actual smaller-ball inclusion. -/
theorem radialLocalPotential_restrictOpenOfSubset (B : ℝ → ℝ) {r R : ℝ} (h : r ≤ R) :
    let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let V : TopologicalSpace.Opens E := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    ∀ (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (k : C^∞⟮𝓘(ℝ, E), V; ℝ⟯),
      (∀ x : U, f x = B (‖(x : E)‖ ^ 2)) →
      (∀ x : V, k x = B (‖(x : E)‖ ^ 2)) →
      f.comp ⟨TopologicalSpace.Opens.inclusion (Metric.ball_subset_ball h),
        contMDiff_inclusion (I := 𝓘(ℝ, E)) (Metric.ball_subset_ball h)⟩ = k := by
  intro U V f k hf hk
  ext x
  change f (TopologicalSpace.Opens.inclusion (Metric.ball_subset_ball h) x) = k x
  rw [hf, hk]

end DifferentialGeometry.Geometry
