/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopTranslationEstimate
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopSizeReverse

/-! # Weighted size of an actual inverse-product difference

Exact radial reversal turns the affine translation of `a⁻¹*b` into
`A(a)(b-a)`. Thus the comparison uses the ordinary difference of actual
rotations and launch vectors, without an extra rotation-translation term.
This is the geometric bridge to finite-dimensional short-basis packing.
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

/-- Weighted inverse-product size differs from the ordinary rotation-and-vector
separation by at most a quadratic size error. The actual curvature and chart
remain fixed; the reversed loop is specified by its actual radial path. -/
theorem intrinsicShortLoopSize_inverse_mul_le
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
    {σ : ℝ} (hσ : 0 < σ) (hKσ : K ≤ σ ^ 2)
    (a b ai : IntrinsicShortLoop g hEnorm p R)
    (hrev : ∀ t : ℝ, intrinsicFramedExp g hEnorm p (t • (ai : E)) =
      intrinsicFramedExp g hEnorm p ((1 - t) • (a : E)))
    (hab : ‖(ai : E)‖ + ‖(b : E)‖ < R)
    (hbudget : 3 * (‖(a : E)‖ + ‖(b : E)‖) < R)
    (ha : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) a ≤ 1 / 1000)
    (hb : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) b ≤ 1 / 1000) :
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
    m (intrinsicShortLoopMul g hEnorm p hloc ai b hab) ≤
      max ‖(A b).toContinuousLinearMap - (A a).toContinuousLinearMap‖
        (σ * ‖(b : E) - (a : E)‖) + 108 * m a * m b := by
  dsimp only
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  let c := intrinsicShortLoopMul g hEnorm p hloc ai b hab
  have hm (z : IntrinsicShortLoop g hEnorm p R) :
      m z = max ‖(A z).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
        (σ * ‖(z : E)‖) := by
    simp only [m, intrinsicShortLoopSize, Real.sqrt_sq hσ.le, A]
  have hAi : A ai = (A a).symm :=
    intrinsicShortLoopRotation_of_reverse g hEnorm p hloc G e ho hmetric he hrad a ai hrev
  have hiv : (ai : E) = -A a (a : E) :=
    intrinsicShortLoop_reverse_eq_neg_rotation_apply
      g hEnorm p hloc G e he ho hmetric he0 hrad a ai hrev
  have hin : ‖(ai : E)‖ = ‖(a : E)‖ := by rw [hiv, norm_neg, LinearIsometryEquiv.norm_map]
  have hma : 0 ≤ m a := intrinsicShortLoopSize_nonneg g hEnorm p hloc G e ho hmetric _ a
  have hmb : 0 ≤ m b := intrinsicShortLoopSize_nonneg g hEnorm p hloc G e ho hmetric _ b
  have hxa : σ * ‖(a : E)‖ ≤ m a := (le_max_right _ _).trans_eq (hm a).symm
  have hyb : σ * ‖(b : E)‖ ≤ m b := (le_max_right _ _).trans_eq (hm b).symm
  have hxy : σ * ‖(a : E)‖ + σ * ‖(b : E)‖ ≤ (2 : ℝ) / 1000 := by linarith
  have hrotError : 108 * K * ‖(a : E)‖ * ‖(b : E)‖ ≤ 108 * m a * m b := by
    calc
      _ ≤ 108 * σ ^ 2 * ‖(a : E)‖ * ‖(b : E)‖ := by gcongr
      _ = 108 * (σ * ‖(a : E)‖) * (σ * ‖(b : E)‖) := by ring
      _ ≤ _ := by gcongr
  have hlengthError : σ * (540 * K * ‖(a : E)‖ * ‖(b : E)‖ *
      (‖(a : E)‖ + ‖(b : E)‖)) ≤ 108 * m a * m b := by
    calc
      _ ≤ σ * (540 * σ ^ 2 * ‖(a : E)‖ * ‖(b : E)‖ *
          (‖(a : E)‖ + ‖(b : E)‖)) := by gcongr
      _ = 540 * (σ * ‖(a : E)‖) * (σ * ‖(b : E)‖) *
          (σ * ‖(a : E)‖ + σ * ‖(b : E)‖) := by ring
      _ ≤ 540 * m a * m b * (2 / 1000) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hma hmb]
  let L := (A b).toContinuousLinearMap.comp (A a).symm.toContinuousLinearMap
  have hL : ‖L - ContinuousLinearMap.id ℝ E‖ ≤
      ‖(A b).toContinuousLinearMap - (A a).toContinuousLinearMap‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    have hh := ((A b).toContinuousLinearMap - (A a).toContinuousLinearMap).le_opNorm
      ((A a).symm v)
    change ‖A b ((A a).symm v) - A a ((A a).symm v)‖ ≤ _ at hh
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] at hh
    exact hh
  have hr := norm_intrinsicShortLoopRotation_mul_sub_comp_le_mul_norm
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad ai b hab (by rwa [hin])
  change ‖(A c).toContinuousLinearMap -
    (A b).toContinuousLinearMap.comp (A ai).toContinuousLinearMap‖ ≤ _ at hr
  rw [hAi, hin] at hr
  have hrot : ‖(A c).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤
      ‖(A b).toContinuousLinearMap - (A a).toContinuousLinearMap‖ + 108 * m a * m b := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (A c).toContinuousLinearMap L
      (ContinuousLinearMap.id ℝ E)
    have hh' := hr.trans hrotError
    linarith
  have hp := norm_intrinsicShortLoopMul_sub_affine_le_mul_norm
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad ai b hab
      (by rwa [hin])
  change ‖(c : E) - (ai : E) - (A ai).symm (b : E)‖ ≤ _ at hp
  rw [hin, hAi, LinearIsometryEquiv.symm_symm, hiv] at hp
  have heq : (c : E) - -A a (a : E) - A a (b : E) =
      (c : E) - A a ((b : E) - (a : E)) := by rw [map_sub]; abel
  rw [heq] at hp
  have hlen : σ * ‖(c : E)‖ ≤ σ * ‖(b : E) - (a : E)‖ + 108 * m a * m b := by
    have hh : ‖(c : E)‖ ≤ ‖(c : E) - A a ((b : E) - (a : E))‖ +
        ‖A a ((b : E) - (a : E))‖ := by
      simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub
        (c : E) (A a ((b : E) - (a : E))) 0
    rw [LinearIsometryEquiv.norm_map] at hh
    have hh' := mul_le_mul_of_nonneg_left (hh.trans
      (add_le_add hp le_rfl)) hσ.le
    nlinarith
  change m c ≤ _
  rw [hm]
  apply max_le
  · exact hrot.trans (add_le_add (le_max_left _ _) le_rfl)
  · exact hlen.trans (add_le_add (le_max_right _ _) le_rfl)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
