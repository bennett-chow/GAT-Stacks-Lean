/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.AlongCurve.LocalIsometry

/-! # Frames projected by the actual local-diffeomorphism differential -/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The frame obtained by applying the actual local-diffeomorphism differential. -/
def projectedFrame {F : E → M} {x : E}
    (hF : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ F x)
    (e : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x) : E ≃L[ℝ] TangentSpace I (F x) :=
  e.trans (hF.mfderivToContinuousLinearEquiv (by simp))

@[simp] theorem projectedFrame_apply {F : E → M} {x : E}
    (hF : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ F x)
    (e : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x) (v : E) :
    projectedFrame hF e v = mfderiv 𝓘(ℝ, E) I F x (e v) := by
  change (hF.mfderivToContinuousLinearEquiv (by simp)).toContinuousLinearMap (e v) = _
  rw [hF.mfderivToContinuousLinearEquiv_coe (by simp)]

end Normed
section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Projection by an actual local isometry preserves the frame's inner products. -/
theorem projectedFrame_inner
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (g : SmoothRiemannianMetric I M)
    {F : E → M} {x : E} (hF : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ F x)
    (e : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hmetric : ∀ v w : E, G.inner x v w =
      g.inner (F x) (mfderiv 𝓘(ℝ, E) I F x v) (mfderiv 𝓘(ℝ, E) I F x w))
    (he : ∀ v w, G.inner x (e v) (e w) = inner ℝ v w) (v w : E) :
    g.inner (F x) (projectedFrame hF e v) (projectedFrame hF e w) = inner ℝ v w := by
  rw [projectedFrame_apply, projectedFrame_apply]
  exact (hmetric (e v) (e w)).symm.trans (he v w)

/-- An isometric transport between orthonormal frames has orthogonal frame
coordinates. The coordinate map is the actual composition of the three maps. -/
theorem frame_transport_coordinates_inner
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (x y : E)
    (ex : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (ey : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) y)
    (T : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] TangentSpace 𝓘(ℝ, E) y)
    (hex : ∀ v w, G.inner x (ex v) (ex w) = inner ℝ v w)
    (hey : ∀ v w, G.inner y (ey v) (ey w) = inner ℝ v w)
    (hT : ∀ v w, G.inner y (T v) (T w) = G.inner x v w) (v w : E) :
    inner ℝ (((ex.trans T).trans ey.symm) v) (((ex.trans T).trans ey.symm) w) =
      inner ℝ v w := by
  rw [← hey]
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact (hT (ex v) (ex w)).trans (hex v w)

end Inner
end DifferentialGeometry.Geometry.Connection
