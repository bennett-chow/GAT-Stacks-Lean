/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotation
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopLaws

/-! # The actual rotation of the constant short loop -/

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

/-- The constant short loop has exactly the identity rotation. -/
theorem intrinsicShortLoopRotation_unit (hR : 0 < R) :
    intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
      (intrinsicShortLoopUnit g hEnorm p hR) = LinearIsometryEquiv.refl ℝ E := by
  apply LinearIsometryEquiv.ext
  intro v
  have hzero : (0 : E) ∈ Metric.ball (0 : E) R := Metric.mem_ball_self hR
  apply (projectedFrame (hloc ⟨0, hzero⟩) (e 0)).injective
  simpa only [projectedFrame_apply] using!
    intrinsicShortLoopRotation_project g hEnorm p hloc G e ho hmetric
      (intrinsicShortLoopUnit g hEnorm p hR) v

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
