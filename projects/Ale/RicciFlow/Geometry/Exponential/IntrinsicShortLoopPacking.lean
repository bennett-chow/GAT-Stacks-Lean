/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRatioEstimate
import RicciFlow.Analysis.Normed.RelativePacking

/-! # A dimensional bound from actual inverse-product minimality

The actual loop family is placed in `(E →L[ℝ] E) × E` by its rotation
minus the identity and its weighted launch vector. Actual inverse-product
comparison gives relative separation in this normed space. The resulting
bound is `5^(n²+n)`, with no logarithmic coordinates or BK numeric claim.
This theorem does not construct a greedy family or prove nilpotence.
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

/-- Actual inverse-product minimality bounds the number of small nonidentity
loops solely by dimension. Every reverse and partial-product margin is geometric;
the minimality hypothesis is the one to be supplied by a greedy short basis. -/
theorem card_intrinsicShortLoop_le_of_inverse_mul_minimality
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
    (s : Finset (IntrinsicShortLoop g hEnorm p R))
    (hne : ∀ a ∈ s, (a : E) ≠ 0)
    (hsmall : ∀ a ∈ s,
      intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) a ≤ 1 / 1000)
    (hbudget : ∀ a ∈ s, 6 * ‖(a : E)‖ < R)
    (hminimal : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      ∀ ai : IntrinsicShortLoop g hEnorm p R,
      (∀ t : ℝ, intrinsicFramedExp g hEnorm p (t • (ai : E)) =
        intrinsicFramedExp g hEnorm p ((1 - t) • (a : E))) →
      ∀ hab : ‖(ai : E)‖ + ‖(b : E)‖ < R,
        max (intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) a)
          (intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) b) ≤
          intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
            (intrinsicShortLoopMul g hEnorm p hloc ai b hab)) :
    s.card ≤ 5 ^ ((Module.finrank ℝ E) ^ 2 + Module.finrank ℝ E) := by
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  let F : IntrinsicShortLoop g hEnorm p R → (E →L[ℝ] E) × E :=
    fun a => ((A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E, σ • (a : E))
  have hm (a : IntrinsicShortLoop g hEnorm p R) : ‖F a‖ = m a := by
    simp only [F, Prod.norm_def, norm_smul, Real.norm_of_nonneg hσ.le,
      m, intrinsicShortLoopSize, Real.sqrt_sq hσ.le, A]
  have hdiff (a b : IntrinsicShortLoop g hEnorm p R) :
      ‖F a - F b‖ = max ‖(A b).toContinuousLinearMap - (A a).toContinuousLinearMap‖
        (σ * ‖(b : E) - (a : E)‖) := by
    change max ‖((A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E) -
      ((A b).toContinuousLinearMap - ContinuousLinearMap.id ℝ E)‖
      ‖σ • (a : E) - σ • (b : E)‖ = _
    have hh : ((A a).toContinuousLinearMap - ContinuousLinearMap.id ℝ E) -
        ((A b).toContinuousLinearMap - ContinuousLinearMap.id ℝ E) =
        (A a).toContinuousLinearMap - (A b).toContinuousLinearMap := by abel
    rw [hh, ← smul_sub, norm_smul, Real.norm_of_nonneg hσ.le]
    simp only [norm_sub_rev]
  have hFne (a : IntrinsicShortLoop g hEnorm p R) (ha : a ∈ s) : F a ≠ 0 := by
    intro hzero
    have hz : σ • (a : E) = 0 := congrArg Prod.snd hzero
    exact (smul_ne_zero hσ.ne' (hne a ha)) hz
  have hsep (a : IntrinsicShortLoop g hEnorm p R) (ha : a ∈ s)
      (b : IntrinsicShortLoop g hEnorm p R) (hb : b ∈ s) (habne : a ≠ b) :
      max (‖F a‖ - (1 / 2 : ℝ) * ‖F b‖) (‖F b‖ - (1 / 2 : ℝ) * ‖F a‖) ≤
        ‖F a - F b‖ := by
    obtain ⟨ai, hai, hrai, _, _⟩ := exists_intrinsicShortLoop_inverse_eq_norm
      g hEnorm p hloc a (by linarith [hbudget a ha, norm_nonneg (a : E)])
    have hab : ‖(ai : E)‖ + ‖(b : E)‖ < R := by
      rw [hai]
      linarith [hbudget a ha, hbudget b hb, norm_nonneg (a : E), norm_nonneg (b : E)]
    have hp := intrinsicShortLoopSize_inverse_mul_le g hEnorm hK hsec p hR hloc G e
      he ho hframe hmetric he0 hcomp hrad hσ hKσ a b ai hrai hab
      (by linarith [hbudget a ha, hbudget b hb]) (hsmall a ha) (hsmall b hb)
    have hlow := hminimal a ha b hb habne ai hrai hab
    have hmax : max (m a) (m b) ≤ ‖F a - F b‖ + 108 * m a * m b := by
      rw [hdiff]
      exact hlow.trans hp
    have hma : 0 ≤ m a := intrinsicShortLoopSize_nonneg g hEnorm p hloc G e ho hmetric _ a
    have hmb : 0 ≤ m b := intrinsicShortLoopSize_nonneg g hEnorm p hloc G e ho hmetric _ b
    have hEa : 108 * m a * m b ≤ (1 / 2 : ℝ) * m a := by
      have hh := mul_le_mul_of_nonneg_left (hsmall b hb) (show 0 ≤ 108 * m a by positivity)
      nlinarith
    have hEb : 108 * m a * m b ≤ (1 / 2 : ℝ) * m b := by
      have hh := mul_le_mul_of_nonneg_right (hsmall a ha) (show 0 ≤ 108 * m b by positivity)
      nlinarith
    rw [hm, hm]
    apply max_le
    · have hh := (le_max_left (m a) (m b)).trans hmax
      linarith
    · have hh := (le_max_right (m a) (m b)).trans hmax
      linarith
  have hcard := s.card_le_pow_finrank_of_relative_separation F (le_refl (1 / 2 : ℝ)) hFne hsep
  have hdim : Module.finrank ℝ ((E →L[ℝ] E) × E) =
      (Module.finrank ℝ E) ^ 2 + Module.finrank ℝ E := by
    rw [Module.finrank_prod, ← (LinearMap.toContinuousLinearMap :
      (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E)).finrank_eq, Module.finrank_linearMap, pow_two]
  rwa [hdim] at hcard

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
