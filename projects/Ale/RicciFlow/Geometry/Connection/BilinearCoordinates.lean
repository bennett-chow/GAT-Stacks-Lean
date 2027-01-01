/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.FrameCoordinates
import RicciFlow.Geometry.Hodge.FrameTensorProjection

/-! # Actual bilinear tensor coefficients in a metric coframe

The two input slots and the output are all transported by the same actual
coframe. The genuine tensor mean becomes a globally constant bilinear map.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry
open DifferentialForm Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- The actual bilinear tensor in fixed Euclidean coefficient coordinates. -/
def metricFrameBilinearCoordinates (x : M)
    (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  let q := metricFrameCoordinates g X hframe horth x
  q.arrowCongr (q.arrowCongr q) T

theorem metricFrameBilinearCoordinates_apply (x : M)
    (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (a b : EuclideanSpace ℝ ι) :
    metricFrameBilinearCoordinates g X hframe horth x T a b =
      metricFrameCoordinates g X hframe horth x
        (T ((metricFrameCoordinates g X hframe horth x).symm a)
          ((metricFrameCoordinates g X hframe horth x).symm b)) := rfl

private theorem coordinates_symm_basis (x : M) (i : ι) :
    (metricFrameCoordinates g X hframe horth x).symm (EuclideanSpace.basisFun ι ℝ i) =
      X i x := by
  apply (metricFrameCoordinates g X hframe horth x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply PiLp.ext
  intro j
  rw [metricFrameCoordinates_apply, horth, EuclideanSpace.basisFun_apply,
    PiLp.single_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h, Ne.symm h]

variable [T2Space M] [CompactSpace M]

/-- The genuine mean tensor has one fixed bilinear coefficient map on the
whole manifold, even when the manifold is disconnected. -/
theorem metricFrameBilinearCoordinates_mean_eq
    (α : ι → DifferentialForm I M 2) (x y : M) :
    metricFrameBilinearCoordinates g X hframe horth x
      (frameTensorMeanProjection g X hframe horth α x) =
    metricFrameBilinearCoordinates g X hframe horth y
      (frameTensorMeanProjection g X hframe horth α y) := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun ι ℝ).toBasis.ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun ι ℝ).toBasis.ext
  intro j
  apply PiLp.ext
  intro k
  change (metricFrameBilinearCoordinates g X hframe horth x
    (frameTensorMeanProjection g X hframe horth α x)
    (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)) k =
    (metricFrameBilinearCoordinates g X hframe horth y
    (frameTensorMeanProjection g X hframe horth α y)
    (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)) k
  simp only [metricFrameBilinearCoordinates_apply,
    coordinates_symm_basis, metricFrameCoordinates_apply, frameTensorMeanProjection_coefficient]

end DifferentialGeometry
