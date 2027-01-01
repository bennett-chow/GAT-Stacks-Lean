/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopWeightedControl
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopSizeReverse

/-! # Weighted actual commutators in the Buser–Karcher orientation

The endpoint is the actual restricted product `a*b*a⁻¹*b⁻¹`. The independent
translation weight `σ` dominates `sqrt(K)` without altering any actual-curvature
chart assumption. Exact reverse paths preserve the weighted control quantity.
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

/-- The actual four-leg commutator contracts for an independent translation
weight, on the unchanged actual-curvature chart. All inverse endpoints and the
literal four-factor realization are constructed. -/
theorem exists_intrinsicShortLoop_commutator_weighted_control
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
    (a b : IntrinsicShortLoop g hEnorm p R) (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hbudget : 10 * (‖(a : E)‖ + ‖(b : E)‖) < R)
    (ha : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) a ≤ 1 / 1000)
    (hb : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) b ≤ 1 / 1000) :
    let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
    let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
    ∃ ai bi k : IntrinsicShortLoop g hEnorm p R,
      ‖(ai : E)‖ = ‖(a : E)‖ ∧ ‖(bi : E)‖ = ‖(b : E)‖ ∧
      intrinsicShortLoopDeck g hEnorm p hloc a ai = 0 ∧
      intrinsicShortLoopDeck g hEnorm p hloc ai a = 0 ∧
      intrinsicShortLoopDeck g hEnorm p hloc b bi = 0 ∧
      intrinsicShortLoopDeck g hEnorm p hloc bi b = 0 ∧
      (k : E) = intrinsicShortLoopDeck g hEnorm p hloc c
        (intrinsicShortLoopDeck g hEnorm p hloc ai bi) ∧
      m k ≤ 220 * m a * m b ∧ m k ≤ (1 / 4 : ℝ) * min (m a) (m b) := by
  dsimp only
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  have hcn : ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ :=
    intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
  obtain ⟨ai, hai, hrai, haai, haia⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc a (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
  obtain ⟨bi, hbi, hrbi, hbbi, hbib⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc b (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
  have hmai : m ai = m a :=
    intrinsicShortLoopSize_of_reverse g hEnorm p hloc G e he ho hmetric he0 hrad a ai hrai (σ ^ 2)
  have hmbi : m bi = m b :=
    intrinsicShortLoopSize_of_reverse g hEnorm p hloc G e he ho hmetric he0 hrad b bi hrbi (σ ^ 2)
  have habi : ‖(ai : E)‖ + ‖(bi : E)‖ < R := by rwa [hai, hbi]
  obtain ⟨i, k, hi, hdii, hidi, hk, _, hmk, hcontract⟩ :=
    exists_intrinsicShortLoop_inverse_product_weighted_control
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ ai bi habi
      (by rwa [hai, hbi]) (hmai.trans_le ha) (hmbi.trans_le hb)
  let d := intrinsicShortLoopMul g hEnorm p hloc bi ai (by rw [hai, hbi]; linarith)
  have hdn : ‖(d : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ := by
    have hh := intrinsicShortLoopMul_norm_le g hEnorm p hloc bi ai
      (by rw [hai, hbi]; linarith)
    change ‖(d : E)‖ ≤ _ at hh
    rw [hai, hbi] at hh
    linarith
  change ‖(i : E)‖ = ‖(d : E)‖ at hi
  have hcdi : intrinsicShortLoopDeck g hEnorm p hloc c d = 0 := by
    have hh := intrinsicShortLoopDeck_mul g hEnorm p hloc a b hab
      (show (d : E) ∈ Metric.ball (0 : E) (R - (‖(a : E)‖ + ‖(b : E)‖)) by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    have hinner : intrinsicShortLoopDeck g hEnorm p hloc b d = (ai : E) :=
      intrinsicShortLoopDeck_inverse_comp g hEnorm p hloc bi b hbbi (by
        rw [hai, hbi]
        linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    exact hh.symm.trans ((congrArg (intrinsicShortLoopDeck g hEnorm p hloc a) hinner).trans haai)
  have hci : c = i :=
    intrinsicShortLoop_inverse_eq g hEnorm p hloc d i c hdii hcdi (by
      rw [hi]
      linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
  change (k : E) = intrinsicShortLoopDeck g hEnorm p hloc i
    (intrinsicShortLoopDeck g hEnorm p hloc ai bi) at hk
  rw [← hci] at hk
  change m k ≤ 220 * m ai * m bi at hmk
  change m k ≤ (1 / 4 : ℝ) * min (m ai) (m bi) at hcontract
  rw [hmai, hmbi] at hmk hcontract
  exact ⟨ai, bi, k, hai, hbi, haai, haia, hbbi, hbib, hk, hmk, hcontract⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
