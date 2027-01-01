/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicRadialFrameTransition
import RicciFlow.Geometry.Exponential.IntrinsicFrameComparison

/-! # Actual radial-frame transitions approximate short-loop holonomy

The reverse radial lift gives an actual loop, and the exact projected-frame
identity identifies the relative frame transition with its rotation followed
by the actual parallel-transport error. All norms are the original operator norm.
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
variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
  {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
    (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
  (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
  (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
  (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
  (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
    G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)


/-- Two points of one actual exponential fiber determine an actual short loop
whose rotation approximates their projected-frame transition. The loop length
is bounded by the sum of their radial lengths. -/
theorem exists_intrinsicRadialFrameTransition_rotation
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K)
    (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    (y z : Metric.ball (0 : E) R) (hsum : ‖(y : E)‖ + ‖(z : E)‖ < R)
    (himage : intrinsicFramedExp g hEnorm p y = intrinsicFramedExp g hEnorm p z) :
    ∃ a : IntrinsicShortLoop g hEnorm p R,
      ‖(a : E)‖ ≤ ‖(y : E)‖ + ‖(z : E)‖ ∧
      ‖(intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric y z himage
        ).toContinuousLinearMap -
        (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap‖ ≤
          36 * K * (‖(y : E)‖ + ‖(z : E)‖) * ‖(z : E)‖ := by
  obtain ⟨a, ha, U, hp, hlen, hUinner, hU, hproject⟩ :=
    exists_intrinsic_radial_frame_comparison g hEnorm hK hsec p hR G e he ho hframe
      hmetric hrad hsum himage
  let a' : IntrinsicShortLoop g hEnorm p R :=
    ⟨a, by simpa only [Metric.mem_ball, dist_zero_right] using ha, hp⟩
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a'
  let T := intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric y z himage
  have hRpos : 0 < R := lt_of_le_of_lt (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsum
  have hz : (0 : E) ∈ Metric.ball (0 : E) R := by simpa using hRpos
  have hfactor : T.toContinuousLinearMap =
      A.toContinuousLinearMap.comp U.toContinuousLinearMap := by
    ext w
    apply (projectedFrame (hloc ⟨0, hz⟩) (e 0)).injective
    have ht := intrinsicRadialFrameTransition_project g hEnorm p hloc G e ho hmetric
      y z himage w
    have hp' := hproject (T w) w ht.symm
    have hA := intrinsicShortLoopRotation_project g hEnorm p hloc G e ho hmetric a' (U w)
    exact hp'.symm.trans hA.symm
  refine ⟨a', hlen, ?_⟩
  change ‖T.toContinuousLinearMap - A.toContinuousLinearMap‖ ≤ _
  rw [hfactor]
  have heq : A.toContinuousLinearMap.comp U.toContinuousLinearMap - A.toContinuousLinearMap =
      A.toContinuousLinearMap.comp (U.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) := by
    ext v
    simp
  rw [heq]
  exact (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp A
    (U.toContinuousLinearMap - ContinuousLinearMap.id ℝ E)).le.trans hU

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
