/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotation

/-! # Actual relative coordinates of projected radial frames

Two points of one exponential fiber give an orthogonal coordinate change.
It is the literal composition of their projected frames and satisfies exact
identity and cocycle laws. No path or holonomy approximation is used here.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
  {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
    (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
  (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
  (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
  (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
  (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
    G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)

private def radialFrameCoordinates (y z : Metric.ball (0 : E) R) : E ≃L[ℝ] E :=
  ((projectedFrame (hloc y) (e y)).trans
    (tangentSpaceCast I (intrinsicFramedExp g hEnorm p y)
      (intrinsicFramedExp g hEnorm p z))).trans
    (projectedFrame (hloc z) (e z)).symm

private theorem radialFrameCoordinates_project (y z : Metric.ball (0 : E) R) (v : E) :
    (show E from mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) z
      (e z (radialFrameCoordinates g hEnorm p hloc e y z v))) =
      mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) y (e y v) := by
  change (show E from projectedFrame (hloc z) (e z)
    (radialFrameCoordinates g hEnorm p hloc e y z v)) = _
  simp only [radialFrameCoordinates, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, projectedFrame_apply]
  rfl

include ho hmetric in
private theorem radialFrameCoordinates_inner (y z : Metric.ball (0 : E) R)
    (himage : intrinsicFramedExp g hEnorm p y = intrinsicFramedExp g hEnorm p z)
    (v w : E) :
    inner ℝ (radialFrameCoordinates g hEnorm p hloc e y z v)
      (radialFrameCoordinates g hEnorm p hloc e y z w) = inner ℝ v w := by
  let F := intrinsicFramedExp g hEnorm p
  have hm (x : Metric.ball (0 : E) R) (u v : E) :
      g.inner (F x) (mfderiv 𝓘(ℝ, E) I F x (e x u))
        (mfderiv 𝓘(ℝ, E) I F x (e x v)) = inner ℝ u v :=
    (intrinsicFrameMetric_apply g hEnorm p x (e x u) (e x v)).symm.trans
      ((hmetric x x.property (e x u) (e x v)).symm.trans (ho x u v))
  rw [← hm z]
  change g.inner (F z)
    (show E from mfderiv 𝓘(ℝ, E) I F z
      (e z (radialFrameCoordinates g hEnorm p hloc e y z v)))
    (show E from mfderiv 𝓘(ℝ, E) I F z
      (e z (radialFrameCoordinates g hEnorm p hloc e y z w))) = _
  rw [radialFrameCoordinates_project, radialFrameCoordinates_project]
  exact (congrArg (fun q : M => g.inner q
    (show E from mfderiv 𝓘(ℝ, E) I F y (e y v))
    (show E from mfderiv 𝓘(ℝ, E) I F y (e y w))) himage.symm).trans (hm y v w)

/-- Orthogonal coordinates of the projected frame at `y` in the projected
frame at `z`, for two points of the same actual exponential fiber. -/
def intrinsicRadialFrameTransition (y z : Metric.ball (0 : E) R)
    (himage : intrinsicFramedExp g hEnorm p y = intrinsicFramedExp g hEnorm p z) :
    E ≃ₗᵢ[ℝ] E :=
  (radialFrameCoordinates g hEnorm p hloc e y z).toLinearEquiv.isometryOfInner
    (radialFrameCoordinates_inner g hEnorm p hloc G e ho hmetric y z himage)

/-- The transition is tied to the actual differential of the exponential map. -/
theorem intrinsicRadialFrameTransition_project (y z : Metric.ball (0 : E) R)
    (himage : intrinsicFramedExp g hEnorm p y = intrinsicFramedExp g hEnorm p z) (v : E) :
    (show E from mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) z
      (e z (intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric y z himage v))) =
      mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) y (e y v) :=
  radialFrameCoordinates_project g hEnorm p hloc e y z v

/-- A radial frame has identity transition to itself. -/
theorem intrinsicRadialFrameTransition_refl (y : Metric.ball (0 : E) R) :
    intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric y y rfl =
      LinearIsometryEquiv.refl ℝ E := by
  ext v
  apply (projectedFrame (hloc y) (e y)).injective
  exact intrinsicRadialFrameTransition_project g hEnorm p hloc G e ho hmetric y y rfl v

/-- Relative coordinates of three actual frames satisfy the exact cocycle law. -/
theorem intrinsicRadialFrameTransition_trans (x y z : Metric.ball (0 : E) R)
    (hxy : intrinsicFramedExp g hEnorm p x = intrinsicFramedExp g hEnorm p y)
    (hyz : intrinsicFramedExp g hEnorm p y = intrinsicFramedExp g hEnorm p z) :
    (intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric x y hxy).trans
      (intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric y z hyz) =
      intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric x z (hxy.trans hyz) := by
  ext v
  apply (projectedFrame (hloc z) (e z)).injective
  have h1 := intrinsicRadialFrameTransition_project g hEnorm p hloc G e ho hmetric y z hyz
    (intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric x y hxy v)
  have h2 := intrinsicRadialFrameTransition_project g hEnorm p hloc G e ho hmetric x y hxy v
  have h3 := intrinsicRadialFrameTransition_project g hEnorm p hloc G e ho hmetric x z
    (hxy.trans hyz) v
  exact (h1.trans h2).trans h3.symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
