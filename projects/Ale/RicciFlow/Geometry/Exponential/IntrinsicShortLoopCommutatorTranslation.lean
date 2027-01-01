/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopTranslationEstimate
import RicciFlow.Analysis.Normed.Operator.IsometryDeviation

/-! # Positional control of an actual restricted commutator

The intermediate orientation is `(b*a)⁻¹*(a*b)`, formally
`a⁻¹*b⁻¹*a*b`. This is the inverse-input orientation of BK (2.2.6),
whose convention is `[b,a]=b*a*b⁻¹*a⁻¹`. Every product below is an actual
restricted deck product; no global group structure is inferred.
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

/-- Applying the actual inverse deck map to the difference of the two product
endpoints controls the displacement of the restricted inverse-input commutator. -/
theorem norm_intrinsicShortLoop_inverse_product_le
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
    (a b di : IntrinsicShortLoop g hEnorm p R) (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hdi : ‖(di : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖)
    (hinv : intrinsicShortLoopDeck g hEnorm p hloc di
      (intrinsicShortLoopMul g hEnorm p hloc b a (by simpa only [add_comm] using hab)) = 0)
    (hbudget : 3 * (‖(a : E)‖ + ‖(b : E)‖) < R) :
    let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
    let δ := fun z => ‖(A z).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
    ‖intrinsicShortLoopDeck g hEnorm p hloc di c‖ ≤
      2 * (δ a * ‖(b : E)‖ + δ b * ‖(a : E)‖ +
        1080 * K * ‖(a : E)‖ * ‖(b : E)‖ * (‖(a : E)‖ + ‖(b : E)‖)) := by
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  let d := intrinsicShortLoopMul g hEnorm p hloc b a (by simpa only [add_comm] using hab)
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let δ := fun z => ‖(A z).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
  let Q := 540 * K * ‖(a : E)‖ * ‖(b : E)‖ * (‖(a : E)‖ + ‖(b : E)‖)
  have hcn : ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ :=
    intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
  have hdn : ‖(d : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ := by
    simpa only [add_comm] using intrinsicShortLoopMul_norm_le g hEnorm p hloc b a
      (by simpa only [add_comm] using hab)
  have hc : ‖(c : E) - (a : E) - (A a).symm (b : E)‖ ≤ Q :=
    norm_intrinsicShortLoopMul_sub_affine_le_mul_norm
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad a b hab hbudget
  have hd : ‖(d : E) - (b : E) - (A b).symm (a : E)‖ ≤ Q := by
    have hh := norm_intrinsicShortLoopMul_sub_affine_le_mul_norm
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad b a
      (by simpa only [add_comm] using hab) (by simpa only [add_comm] using hbudget)
    convert hh using 1
    dsimp only [Q]
    ring
  have hrot (z : IntrinsicShortLoop g hEnorm p R) (v : E) :
      ‖(A z).symm v - v‖ ≤ δ z * ‖v‖ := by
    have hmaps (L : E ≃ₗᵢ[ℝ] E) :
        L.toContinuousLinearMap = L.toContinuousLinearEquiv.toContinuousLinearMap := by
      ext w
      rfl
    have hh := ((A z).symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ E).le_opNorm v
    rw [hmaps, LinearIsometryEquiv.norm_symm_sub_id, ← hmaps] at hh
    exact hh
  have hdiff : ‖(c : E) - (d : E)‖ ≤ δ a * ‖(b : E)‖ + δ b * ‖(a : E)‖ + 2 * Q := by
    have heq : (c : E) - (d : E) =
        ((c : E) - (a : E) - (A a).symm (b : E)) -
          ((d : E) - (b : E) - (A b).symm (a : E)) +
          (((A a).symm (b : E) - (b : E)) - ((A b).symm (a : E) - (a : E))) := by abel
    rw [heq]
    calc
      _ ≤ (‖(c : E) - (a : E) - (A a).symm (b : E)‖ +
          ‖(d : E) - (b : E) - (A b).symm (a : E)‖) +
          (‖(A a).symm (b : E) - (b : E)‖ + ‖(A b).symm (a : E) - (a : E)‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
      _ ≤ (Q + Q) + (δ a * ‖(b : E)‖ + δ b * ‖(a : E)‖) :=
        add_le_add (add_le_add hc hd) (add_le_add (hrot a b) (hrot b a))
      _ = _ := by ring
  have hball (z : E) (hz : ‖z‖ ≤ ‖(a : E)‖ + ‖(b : E)‖) :
      z ∈ Metric.ball (0 : E) (R - ‖(di : E)‖) := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg (a : E), norm_nonneg (b : E)]
  have hLip := lipschitzOnWith_intrinsicShortLoopDeck g hEnorm p hloc G hmetric hcomp di
  have hh := hLip.dist_le_mul (c : E) (hball c hcn) (d : E) (hball d hdn)
  change intrinsicShortLoopDeck g hEnorm p hloc di d = 0 at hinv
  simp only [dist_eq_norm, hinv, sub_zero, NNReal.coe_ofNat] at hh
  apply hh.trans
  convert mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 2) using 1
  dsimp only [Q]
  ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
