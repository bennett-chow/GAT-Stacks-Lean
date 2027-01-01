/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopSize
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationInverse
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopReverseVector
import RicciFlow.Analysis.Normed.Operator.IsometryDeviation

/-! # Reversal preserves actual short-loop size

Exact radial reversal preserves launch length and inverts the actual
orthogonal rotation, so both components of the size remain unchanged.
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

/-- Exact reversal preserves rotation-and-curvature-scaled length size. -/
theorem intrinsicShortLoopSize_of_reverse
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ y : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) y)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun y => (⟨y, e y w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ y v w, G.inner y (e y v) (e y w) = inner ℝ v w)
    (hmetric : ∀ y ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner y v w = intrinsicFrameMetric g hEnorm p y v w)
    (he0 : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
    (hrad : ∀ y w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • y)
      (fun s => e (s • y) w) univ t = 0)
    (a b : IntrinsicShortLoop g hEnorm p R)
    (hrev : ∀ t : ℝ, intrinsicFramedExp g hEnorm p (t • (b : E)) =
      intrinsicFramedExp g hEnorm p ((1 - t) • (a : E))) :
    ∀ K : ℝ, intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric K b =
      intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric K a := by
  intro K
  have hA := intrinsicShortLoopRotation_of_reverse g hEnorm p hloc G e ho hmetric he hrad a b hrev
  have hv := intrinsicShortLoop_reverse_eq_neg_rotation_apply
    g hEnorm p hloc G e he ho hmetric he0 hrad a b hrev
  have hn : ‖(b : E)‖ = ‖(a : E)‖ := by
    rw [hv, norm_neg, LinearIsometryEquiv.norm_map]
  unfold intrinsicShortLoopSize
  rw [hA, hn]
  congr 1
  have hmaps (L : E ≃ₗᵢ[ℝ] E) :
      L.toContinuousLinearMap = L.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext w
    rfl
  rw [hmaps, hmaps, LinearIsometryEquiv.norm_symm_sub_id]

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
