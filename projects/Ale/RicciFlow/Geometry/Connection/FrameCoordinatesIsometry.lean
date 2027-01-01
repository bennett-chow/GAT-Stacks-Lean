/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.FrameCoordinatesAction

/-! # The actual orthogonal coefficient action of a metric fiber isometry

The operator is the precise transpose of the given frame row matrix. Its
isometry property is proved from the actual metric fiber map, without replacing
the tangent norm by the metric norm.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An actual metric fiber isomorphism gives the linear isometry represented
by exactly the transpose of its row action on the full metric frame. -/
theorem exists_linearIsometryEquiv_of_frame_action
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {x y : M} (F : TangentSpace I x ≃L[ℝ] TangentSpace I y)
    (hmetric : ∀ v, g.inner y (F v) (F v) = g.inner x v v)
    (A : ι → ι → ℝ) (hF : ∀ i, F (X i x) = ∑ j, A i j • X j y) :
    ∃ L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
      L.toContinuousLinearEquiv.toContinuousLinearMap =
        (Matrix.toEuclideanLin (Matrix.transpose A)).toContinuousLinearMap := by
  let qx := metricFrameCoordinates g X hframe horth x
  let qy := metricFrameCoordinates g X hframe horth y
  let R := qx.symm.trans (F.trans qy)
  have hnorm (a : EuclideanSpace ℝ ι) : ‖R a‖ = ‖a‖ := by
    change ‖metricFrameCoordinates g X hframe horth y (F (qx.symm a))‖ = ‖a‖
    rw [norm_metricFrameCoordinates, hmetric, ← norm_metricFrameCoordinates g X hframe horth]
    exact congrArg norm (qx.apply_symm_apply a)
  let L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    { R.toLinearEquiv with norm_map' := hnorm }
  refine ⟨L, ?_⟩
  apply ContinuousLinearMap.ext
  intro a
  have h := congrArg (fun T : TangentSpace I x →L[ℝ] EuclideanSpace ℝ ι => T (qx.symm a))
    (metricFrameCoordinates_comp_of_frame_action g X hframe horth
      F.toContinuousLinearMap A hF)
  change qy (F (qx.symm a)) =
    (Matrix.toEuclideanLin (Matrix.transpose A)).toContinuousLinearMap (qx (qx.symm a)) at h
  change qy (F (qx.symm a)) =
    (Matrix.toEuclideanLin (Matrix.transpose A)).toContinuousLinearMap a
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

end DifferentialGeometry
