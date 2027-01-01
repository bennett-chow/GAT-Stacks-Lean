/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoop
import RicciFlow.Geometry.Metric.ProjectedFrame

/-! # The actual radial-frame rotation of a short loop

The frames at the loop endpoint and zero project to the same tangent space.
Their actual relative coordinate map is orthogonal. For the partial product
`D_a(b)`, forward parallel transport has reversed multiplication order.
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

private theorem zero_mem (a : IntrinsicShortLoop g hEnorm p R) :
    (0 : E) ∈ Metric.ball (0 : E) R := by
  simp only [Metric.mem_ball, dist_self]
  exact (norm_nonneg (a : E)).trans_lt a.property.1

private def frameCoordinates (a : IntrinsicShortLoop g hEnorm p R) : E ≃L[ℝ] E :=
  ((projectedFrame (hloc ⟨a, by
    simpa only [Metric.mem_ball, dist_zero_right] using a.property.1⟩) (e a)).trans
      (tangentSpaceCast I (intrinsicFramedExp g hEnorm p a)
        (intrinsicFramedExp g hEnorm p 0))).trans
    (projectedFrame (hloc ⟨0, zero_mem g hEnorm p a⟩) (e 0)).symm

private theorem frameCoordinates_project (a : IntrinsicShortLoop g hEnorm p R) (v : E) :
    (show E from mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) 0
      (e 0 (frameCoordinates g hEnorm p hloc e a v))) =
    mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) a (e a v) := by
  change (show E from projectedFrame (hloc ⟨0, zero_mem g hEnorm p a⟩) (e 0)
    (frameCoordinates g hEnorm p hloc e a v)) = _
  simp only [frameCoordinates, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, projectedFrame_apply]
  rfl

include ho hmetric in
private theorem frameCoordinates_inner (a : IntrinsicShortLoop g hEnorm p R) (v w : E) :
    inner ℝ (frameCoordinates g hEnorm p hloc e a v)
      (frameCoordinates g hEnorm p hloc e a w) = inner ℝ v w := by
  let F := intrinsicFramedExp g hEnorm p
  have hm (x : E) (hx : x ∈ Metric.ball (0 : E) R) (u v : E) :
      g.inner (F x) (mfderiv 𝓘(ℝ, E) I F x (e x u))
        (mfderiv 𝓘(ℝ, E) I F x (e x v)) = inner ℝ u v :=
    (intrinsicFrameMetric_apply g hEnorm p x (e x u) (e x v)).symm.trans
      ((hmetric x hx (e x u) (e x v)).symm.trans (ho x u v))
  rw [← hm 0 (zero_mem g hEnorm p a)]
  change g.inner (F 0)
    (show E from mfderiv 𝓘(ℝ, E) I F 0 (e 0 (frameCoordinates g hEnorm p hloc e a v)))
    (show E from mfderiv 𝓘(ℝ, E) I F 0 (e 0 (frameCoordinates g hEnorm p hloc e a w))) = _
  rw [frameCoordinates_project, frameCoordinates_project]
  have hp : F 0 = F a := (intrinsicFrame_zero g hEnorm p).trans a.property.2.symm
  calc
    _ = g.inner (F a) (show E from mfderiv 𝓘(ℝ, E) I F a (e a v))
        (show E from mfderiv 𝓘(ℝ, E) I F a (e a w)) := by
      exact congrArg (fun q : M => g.inner q
        (show E from mfderiv 𝓘(ℝ, E) I F a (e a v))
        (show E from mfderiv 𝓘(ℝ, E) I F a (e a w))) hp
    _ = _ := hm a (by simpa only [Metric.mem_ball, dist_zero_right] using a.property.1) v w

/-- The orthogonal coordinate change between the two actual projected radial
frames of a short loop. If the frame is radially parallel, this is its forward
Levi-Civita holonomy in the projected frame at zero. -/
def intrinsicShortLoopRotation (a : IntrinsicShortLoop g hEnorm p R) : E ≃ₗᵢ[ℝ] E :=
  (frameCoordinates g hEnorm p hloc e a).toLinearEquiv.isometryOfInner
    (frameCoordinates_inner g hEnorm p hloc G e ho hmetric a)

/-- The actual rotation is tied to the differential of the exponential map. -/
theorem intrinsicShortLoopRotation_project (a : IntrinsicShortLoop g hEnorm p R) (v : E) :
    (show E from mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) 0
      (e 0 (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a v))) =
    mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) a (e a v) :=
  frameCoordinates_project g hEnorm p hloc e a v

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
