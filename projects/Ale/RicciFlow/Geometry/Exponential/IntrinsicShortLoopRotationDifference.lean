/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationEstimate
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationInverse

/-! # Actual rotational differences of short loops

The difference is an actual product with the actual reversed second loop.
Its rotation error differs from the input rotation distance by the controlled
product error. Both directions are exposed for class construction.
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

/-- The rotation distance between two actual loops is compared in both
directions with the actual rotation deviation of their short difference.
The difference endpoint and its length bound are constructed. -/
theorem exists_intrinsicShortLoop_rotation_difference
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
    (a b : IntrinsicShortLoop g hEnorm p R)
    (hbudget : 3 * (‖(a : E)‖ + ‖(b : E)‖) < R) :
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    let δ := fun c => ‖(A c).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
    ∃ bi : IntrinsicShortLoop g hEnorm p R,
      ‖(bi : E)‖ = ‖(b : E)‖ ∧
      intrinsicShortLoopDeck g hEnorm p hloc b bi = 0 ∧
      intrinsicShortLoopDeck g hEnorm p hloc bi b = 0 ∧
      ∃ hab : ‖(a : E)‖ + ‖(bi : E)‖ < R,
      let c := intrinsicShortLoopMul g hEnorm p hloc a bi hab
      ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ ∧
      δ c ≤ ‖(A a).toContinuousLinearMap - (A b).toContinuousLinearMap‖ +
        108 * K * ‖(a : E)‖ * ‖(b : E)‖ ∧
      ‖(A a).toContinuousLinearMap - (A b).toContinuousLinearMap‖ ≤
        δ c + 108 * K * ‖(a : E)‖ * ‖(b : E)‖ := by
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  obtain ⟨bi, hbi, hreverse, hbbi, hbib⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc b (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
  have hab : ‖(a : E)‖ + ‖(bi : E)‖ < R := by
    rw [hbi]
    linarith [norm_nonneg (a : E), norm_nonneg (b : E)]
  let c := intrinsicShortLoopMul g hEnorm p hloc a bi hab
  have hAi : A bi = (A b).symm := intrinsicShortLoopRotation_of_reverse
    g hEnorm p hloc G e ho hmetric he hrad b bi hreverse
  let L := (A b).symm.toContinuousLinearMap.comp (A a).toContinuousLinearMap
  have herror := norm_intrinsicShortLoopRotation_mul_sub_comp_le_mul_norm
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a bi hab (by
      rw [hbi]; exact hbudget)
  change ‖(A c).toContinuousLinearMap -
    (A bi).toContinuousLinearMap.comp (A a).toContinuousLinearMap‖ ≤ _ at herror
  rw [hAi, hbi] at herror
  change ‖(A c).toContinuousLinearMap - L‖ ≤
    108 * K * ‖(a : E)‖ * ‖(b : E)‖ at herror
  have hnorm : ‖L - ContinuousLinearMap.id ℝ E‖ =
      ‖(A a).toContinuousLinearMap - (A b).toContinuousLinearMap‖ := by
    have heq : L - ContinuousLinearMap.id ℝ E =
        (A b).symm.toContinuousLinearMap.comp
          ((A a).toContinuousLinearMap - (A b).toContinuousLinearMap) := by
      ext v
      change (A b).symm (A a v) - v = (A b).symm (A a v - A b v)
      simp only [map_sub, LinearIsometryEquiv.symm_apply_apply]
    rw [heq]
    change ‖((A b).symm : E →L[ℝ] E).comp _‖ = _
    exact ContinuousLinearMap.opNorm_linearIsometryEquiv_comp _ _
  refine ⟨bi, hbi, hbbi, hbib, hab, ?_, ?_, ?_⟩
  · have hh := intrinsicShortLoopMul_norm_le g hEnorm p hloc a bi hab
    simpa only [hbi] using hh
  · have hh := norm_sub_le_norm_sub_add_norm_sub (A c).toContinuousLinearMap L
      (ContinuousLinearMap.id ℝ E)
    rw [hnorm] at hh
    exact hh.trans (by linarith)
  · have hh := norm_sub_le_norm_sub_add_norm_sub L (A c).toContinuousLinearMap
      (ContinuousLinearMap.id ℝ E)
    rw [hnorm, norm_sub_rev L] at hh
    exact hh.trans (by linarith)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
