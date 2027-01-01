/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicDeckCoordinates

/-! # Actual affine displacement of intrinsic deck maps

The ordinary coordinate derivative estimate is integrated along a radial
segment. The affine linear part is the inverse of actual forward holonomy.
This quadratic common-scale error does not yet claim the sharper product of
both factor lengths or the cancellation-sensitive commutator estimate.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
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

/-- Actual deck displacement from its affine approximation, with a quadratic
common-scale error obtained from the actual coordinate differential. -/
theorem norm_intrinsicShortLoopDeck_sub_affine_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (he0 : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
    (hcomp : ∀ y ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner y v v ∧ G.inner y v v ≤ 2 * ‖v‖ ^ 2)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    (a : IntrinsicShortLoop g hEnorm p R) {x : E}
    (hbudget : ‖(a : E)‖ + 2 * ‖x‖ < R) :
    let D := intrinsicShortLoopDeck g hEnorm p hloc a
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a
    ‖D x - (a : E) - A.symm x‖ ≤ 216 * K * (‖(a : E)‖ + ‖x‖) ^ 2 * ‖x‖ := by
  let D := intrinsicShortLoopDeck g hEnorm p hloc a
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a
  let f : E → E := fun y => D y - A.symm y
  let f' : E → E →L[ℝ] E := fun y => fderiv ℝ D y - A.symm.toContinuousLinearMap
  have hbudget' (y : E) (hy : y ∈ Metric.closedBall (0 : E) ‖x‖) :
      ‖(a : E)‖ + 2 * ‖y‖ < R := by
    have hy' : ‖y‖ ≤ ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    linarith
  have hf (y : E) (hy : y ∈ Metric.closedBall (0 : E) ‖x‖) :
      HasFDerivWithinAt f (f' y) (Metric.closedBall (0 : E) ‖x‖) y := by
    have hy' : y ∈ Metric.ball (0 : E) (R - ‖(a : E)‖) := by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith [hbudget' y hy, norm_nonneg y]
    have hd := (((intrinsicShortLoopDeck_isLocalDiffeomorphOn g hEnorm p hloc a)
      ⟨y, hy'⟩).mdifferentiableAt (by simp)).differentiableAt.hasFDerivAt
    exact (hd.sub A.symm.toContinuousLinearMap.hasFDerivAt).hasFDerivWithinAt
  have hb (y : E) (hy : y ∈ Metric.closedBall (0 : E) ‖x‖) :
      ‖f' y‖ ≤ 216 * K * (‖(a : E)‖ + ‖x‖) ^ 2 := by
    have hh := norm_fderiv_intrinsicShortLoopDeck_sub_rotation_symm_le
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad a (hbudget' y hy)
    apply hh.trans
    have hy' : ‖y‖ ≤ ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    gcongr
  have hh := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hf hb (Metric.mem_closedBall_self (norm_nonneg x))
    (show x ∈ Metric.closedBall (0 : E) ‖x‖ by simp)
  have heq : f x - f 0 = D x - (a : E) - A.symm x := by
    simp only [f, map_zero, sub_zero]
    rw [show D 0 = (a : E) from intrinsicShortLoopDeck_zero g hEnorm p hloc a]
    abel
  simpa only [heq, sub_zero] using hh

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
