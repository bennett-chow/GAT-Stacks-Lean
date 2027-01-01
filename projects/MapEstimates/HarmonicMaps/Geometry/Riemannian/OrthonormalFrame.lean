/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Metric.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # The unique orthogonal transition between actual metric frames

Two linear frames preserving the original metric inner product differ by one
unique Euclidean linear isometry. This compares frames at the same point only.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The commuting equation determines the unique orthogonal transition from
one actual metric frame to another at the same manifold point. -/
theorem existsUnique_linearIsometryEquiv_between_orthonormal_frames
    (g : SmoothRiemannianMetric I M) (p : M)
    (B₁ B₂ : E ≃L[ℝ] TangentSpace I p)
    (h₁ : ∀ v w, g.inner p (B₁ v) (B₁ w) = inner ℝ v w)
    (h₂ : ∀ v w, g.inner p (B₂ v) (B₂ w) = inner ℝ v w) :
    ∃! Q : E ≃ₗᵢ[ℝ] E, ∀ v, B₁ (Q v) = B₂ v := by
  let A := B₂.toLinearEquiv.trans B₁.symm.toLinearEquiv
  have hA : ∀ v w, inner ℝ (A v) (A w) = inner ℝ v w := by
    intro v w
    calc
      _ = g.inner p (B₁ (A v)) (B₁ (A w)) := (h₁ _ _).symm
      _ = _ := by simpa only [A, LinearEquiv.trans_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearEquiv.apply_symm_apply] using h₂ v w
  let Q := A.isometryOfInner hA
  have hQ : ∀ v, B₁ (Q v) = B₂ v := by
    intro v
    exact B₁.apply_symm_apply (B₂ v)
  refine ⟨Q, hQ, ?_⟩
  intro T hT
  ext v
  exact B₁.injective ((hT v).trans (hQ v).symm)

end DifferentialGeometry.Geometry.Riemannian
end
