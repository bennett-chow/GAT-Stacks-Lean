/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationClasses

/-! # Rotation classes respect actual bounded products

The actual product error and two-sided orthogonal norm invariance compare
products of related inputs. The assertion retains every product budget and
does not yet define a global multiplication on the finite quotient.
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

/-- The rotation distance between actual products is bounded by the two
input rotation distances and the sum of their genuine curvature errors. -/
theorem norm_intrinsicShortLoopRotation_products_sub_le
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
    (a b a' b' : IntrinsicShortLoop g hEnorm p R)
    (hab : ‖(a : E)‖ + ‖(b : E)‖ < R) (hab' : ‖(a' : E)‖ + ‖(b' : E)‖ < R)
    (hbudget : 3 * (‖(a : E)‖ + ‖(b : E)‖) < R)
    (hbudget' : 3 * (‖(a' : E)‖ + ‖(b' : E)‖) < R) :
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    ‖(A (intrinsicShortLoopMul g hEnorm p hloc a b hab)).toContinuousLinearMap -
      (A (intrinsicShortLoopMul g hEnorm p hloc a' b' hab')).toContinuousLinearMap‖ ≤
      ‖(A a).toContinuousLinearMap - (A a').toContinuousLinearMap‖ +
      ‖(A b).toContinuousLinearMap - (A b').toContinuousLinearMap‖ +
      108 * K * (‖(a : E)‖ * ‖(b : E)‖ + ‖(a' : E)‖ * ‖(b' : E)‖) := by
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  let c' := intrinsicShortLoopMul g hEnorm p hloc a' b' hab'
  let L := (A b).toContinuousLinearMap.comp (A a).toContinuousLinearMap
  let L' := (A b').toContinuousLinearMap.comp (A a').toContinuousLinearMap
  let B := (A b).toContinuousLinearMap.comp (A a').toContinuousLinearMap
  have hleft : ‖L - B‖ = ‖(A a).toContinuousLinearMap - (A a').toContinuousLinearMap‖ := by
    dsimp only [L, B]
    rw [← ContinuousLinearMap.comp_sub]
    change ‖(A b : E →L[ℝ] E).comp _‖ = _
    exact ContinuousLinearMap.opNorm_linearIsometryEquiv_comp _ _
  have hright : ‖B - L'‖ = ‖(A b).toContinuousLinearMap - (A b').toContinuousLinearMap‖ := by
    dsimp only [B, L']
    rw [← ContinuousLinearMap.sub_comp]
    change ‖((A b).toContinuousLinearMap - (A b').toContinuousLinearMap).comp
      (A a' : E →L[ℝ] E)‖ = _
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _
  have hlinear : ‖L - L'‖ ≤
      ‖(A a).toContinuousLinearMap - (A a').toContinuousLinearMap‖ +
        ‖(A b).toContinuousLinearMap - (A b').toContinuousLinearMap‖ := by
    have hh := norm_sub_le_norm_sub_add_norm_sub L B L'
    rwa [hleft, hright] at hh
  have hp := norm_intrinsicShortLoopRotation_mul_sub_comp_le_mul_norm
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a b hab hbudget
  have hp' := norm_intrinsicShortLoopRotation_mul_sub_comp_le_mul_norm
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a' b' hab' hbudget'
  change ‖(A c).toContinuousLinearMap - L‖ ≤ _ at hp
  change ‖(A c').toContinuousLinearMap - L'‖ ≤ _ at hp'
  have ht := norm_sub_le_norm_sub_add_norm_sub (A c).toContinuousLinearMap L
    (A c').toContinuousLinearMap
  have ht' := norm_sub_le_norm_sub_add_norm_sub L L' (A c').toContinuousLinearMap
  rw [norm_sub_rev L'] at ht'
  change ‖(A c).toContinuousLinearMap - (A c').toContinuousLinearMap‖ ≤ _
  nlinarith

/-- Two pairs of related half-radius inputs have rotation-related actual
products whenever the products are formed in the original chart. The output
need not itself lie in the half-radius set; that separate length condition is
required when this estimate is used as equality of quotient classes. -/
theorem norm_intrinsicShortLoopRotation_products_sub_lt_of_related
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
    {ρ θ : ℝ} (hbudget : 3 * ρ < R) (hKρ : K * ρ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2)
    (hgap : ∀ a : IntrinsicShortLoop g hEnorm p R, ‖(a : E)‖ < ρ →
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < 1 / 1000 →
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < θ)
    (hθsmall : θ ≤ 1 / 4000)
    (a b a' b' : IntrinsicShortLoop g hEnorm p R)
    (ha : ‖(a : E)‖ < ρ / 2) (hb : ‖(b : E)‖ < ρ / 2)
    (ha' : ‖(a' : E)‖ < ρ / 2) (hb' : ‖(b' : E)‖ < ρ / 2)
    (hab : ‖(a : E)‖ + ‖(b : E)‖ < R) (hab' : ‖(a' : E)‖ + ‖(b' : E)‖ < R)
    (hrel : ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
      (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a').toContinuousLinearMap‖ <
      3 / 4000)
    (hrel' : ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b).toContinuousLinearMap -
      (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b').toContinuousLinearMap‖ <
      3 / 4000) :
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    ‖(A (intrinsicShortLoopMul g hEnorm p hloc a b hab)).toContinuousLinearMap -
      (A (intrinsicShortLoopMul g hEnorm p hloc a' b' hab')).toContinuousLinearMap‖ <
      3 / 4000 := by
  have hρ : 0 < ρ := by linarith [norm_nonneg (a : E)]
  have h1 := norm_intrinsicShortLoopRotation_sub_lt_of_close
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad hbudget hKρ hgap
    a a' ha ha' hrel
  have h2 := norm_intrinsicShortLoopRotation_sub_lt_of_close
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad hbudget hKρ hgap
    b b' hb hb' hrel'
  have hp := norm_intrinsicShortLoopRotation_products_sub_le
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad
    a b a' b' hab hab' (by linarith) (by linarith)
  have he1 : ‖(a : E)‖ * ‖(b : E)‖ ≤ (ρ / 2) * (ρ / 2) := by gcongr
  have he2 : ‖(a' : E)‖ * ‖(b' : E)‖ ≤ (ρ / 2) * (ρ / 2) := by gcongr
  have he : 108 * K * (‖(a : E)‖ * ‖(b : E)‖ + ‖(a' : E)‖ * ‖(b' : E)‖) ≤
      54 * K * ρ ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add he1 he2) (show 0 ≤ 108 * K by positivity)
    nlinarith
  nlinarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
