/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.FrameCoordinatesAction
import RicciFlow.Geometry.Connection.BilinearCoordinates
import RicciFlow.Geometry.Hodge.FrameTorsionEquivariance

/-! # All-slot action on the actual bilinear coefficient tensor

The actual tangent action and its exact coefficient operator transport both
input slots and the output. For the genuine torsion mean, global constancy of
its coefficients turns this into equivariance of one fixed bilinear map.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- Exact coordinate and tangent tensor actions imply the genuine all-slot
bilinear coefficient law. The tangent map need not be invertible. -/
theorem metricFrameBilinearCoordinates_transformation
    {x y : M} (F : TangentSpace I x →L[ℝ] TangentSpace I y)
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hF : (metricFrameCoordinates g X hframe horth y).toContinuousLinearMap.comp F =
      L.comp (metricFrameCoordinates g X hframe horth x).toContinuousLinearMap)
    (Tx : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (Ty : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y)
    (hT : ∀ v w, F (Tx v w) = Ty (F v) (F w))
    (a b : EuclideanSpace ℝ ι) :
    L (metricFrameBilinearCoordinates g X hframe horth x Tx a b) =
      metricFrameBilinearCoordinates g X hframe horth y Ty (L a) (L b) := by
  let qx := metricFrameCoordinates g X hframe horth x
  let qy := metricFrameCoordinates g X hframe horth y
  have hc (v : TangentSpace I x) : qy (F v) = L (qx v) :=
    congrArg (fun T : TangentSpace I x →L[ℝ] EuclideanSpace ℝ ι => T v) hF
  have hi (c : EuclideanSpace ℝ ι) : qy.symm (L c) = F (qx.symm c) := by
    apply qy.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hc, ContinuousLinearEquiv.apply_symm_apply]
  change L (qx (Tx (qx.symm a) (qx.symm b))) =
    qy (Ty (qy.symm (L a)) (qy.symm (L b)))
  rw [← hc, hT, hi, hi]

variable [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The actual fixed coefficient map of the genuine torsion mean is
intertwined by exactly the coframe action matrix. -/
theorem metricFrameBilinearCoordinates_mean_transformation
    (Φ : M ≃ₘ⟮I, I⟯ M)
    (hmetric : ∀ x v w, g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) =
      g.inner x v w)
    (A : ι → ι → ℝ)
    (hAX : ∀ i x, mfderiv I I Φ x (X i x) = ∑ j, A i j • X j (Φ x))
    (x : M) (a b : EuclideanSpace ℝ ι) :
    let L := (Matrix.toEuclideanLin (Matrix.transpose A)).toContinuousLinearMap
    let B := metricFrameBilinearCoordinates g X hframe horth x
      (frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) x)
    L (B a b) = B (L a) (L b) := by
  dsimp only
  have h := metricFrameBilinearCoordinates_transformation g X hframe horth
    (mfderiv I I Φ x) (Matrix.toEuclideanLin (Matrix.transpose A)).toContinuousLinearMap
    (metricFrameCoordinates_comp_of_frame_action g X hframe horth
      (mfderiv I I Φ x) A (fun i => hAX i x))
    (frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) x)
    (frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) (Φ x))
    (mfderiv_torsionMeanProjection_eq g X hframe horth Φ hmetric A hAX x) a b
  rw [← metricFrameBilinearCoordinates_mean_eq g X hframe horth
    (frameTorsionForm g X) x (Φ x)] at h
  exact h

end DifferentialGeometry
