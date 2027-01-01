/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopFrame
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotation

/-! # Actual rotation error under short-loop multiplication

The orthogonal rotations are defined by actual projected radial frames.
The product identity retains the chronological order of the constructed
partial product. The quantitative defect is quadratic in the common scale.
-/

noncomputable section
open Bundle Set MeasureTheory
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

/-- The actual rotations obey the exact reversed-order factorization with
an orthogonal error whose size is supplied by sectional curvature. -/
theorem exists_intrinsicShortLoopRotation_mul_error
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    (a b : IntrinsicShortLoop g hEnorm p R) (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hbudget : ‖(a : E)‖ + 2 * ‖(b : E)‖ < R) :
    let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    ∃ U : E ≃L[ℝ] E,
      (∀ v w, inner ℝ (U v) (U w) = inner ℝ v w) ∧
      ‖U.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤
        36 * K * (‖(c : E)‖ + ‖(b : E)‖) * ‖(b : E)‖ ∧
      ∀ w : E, A c w = A b (A a (U w)) := by
  dsimp only
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  obtain ⟨U, hU, hbound, heq⟩ := exists_intrinsicShortLoopMul_frame_error
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a b hab hbudget
  refine ⟨U, hU, hbound, ?_⟩
  intro w
  let v := (A b).symm (A c w)
  have hstart : (show E from mfderiv 𝓘(ℝ, E) I
      (intrinsicFramedExp g hEnorm p) c (e c w)) =
      mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) b (e b v) := by
    let P : E → E := fun u => mfderiv 𝓘(ℝ, E) I
      (intrinsicFramedExp g hEnorm p) 0 (e 0 u)
    have hcb : A c w = A b v := ((A b).apply_symm_apply (A c w)).symm
    exact (intrinsicShortLoopRotation_project g hEnorm p hloc G e ho hmetric c w).symm.trans
      ((congrArg P hcb).trans
        (intrinsicShortLoopRotation_project g hEnorm p hloc G e ho hmetric b v))
  have hend := heq v w hstart
  have hzero : (0 : E) ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_self]
    exact (norm_nonneg (a : E)).trans_lt a.property.1
  have hcoord : A a (U w) = v := by
    apply (projectedFrame (hloc ⟨0, hzero⟩) (e 0)).injective
    simpa only [projectedFrame_apply] using!
      (intrinsicShortLoopRotation_project g hEnorm p hloc G e ho hmetric a (U w)).trans hend
  exact ((congrArg (A b) hcoord).trans ((A b).apply_symm_apply (A c w))).symm

/-- The actual forward rotations have an operator-norm multiplicative defect
bounded at the same curvature scale as the constructed frame error. -/
theorem norm_intrinsicShortLoopRotation_mul_sub_comp_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    (a b : IntrinsicShortLoop g hEnorm p R) (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hbudget : ‖(a : E)‖ + 2 * ‖(b : E)‖ < R) :
    let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    ‖(A c).toContinuousLinearMap -
      (A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap‖ ≤
      36 * K * (‖(c : E)‖ + ‖(b : E)‖) * ‖(b : E)‖ := by
  dsimp only
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  obtain ⟨U, _, hbound, heq⟩ := exists_intrinsicShortLoopRotation_mul_error
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a b hab hbudget
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖A c v - A b (A a v)‖ ≤ _
  rw [heq v, ← map_sub, ← map_sub, (A b).norm_map, (A a).norm_map]
  exact ((U.toContinuousLinearMap - ContinuousLinearMap.id ℝ E).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg v))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
