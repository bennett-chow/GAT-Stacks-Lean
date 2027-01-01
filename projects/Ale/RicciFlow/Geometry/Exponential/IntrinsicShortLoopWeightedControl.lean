/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorControl

/-! # Weighted contraction on the original exponential chart

The translation weight is an independent positive parameter `σ` with `K ≤ σ²`.
All geometric assumptions retain the actual curvature bound `K`, including the
original chart radius. Only the control quantity uses `σ²`, hence translation
weight `σ`. This is the weight needed for scale-dependent short-basis arguments.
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

/-- Independent translation weighting preserves commutator contraction on the
original actual-curvature chart. The size parameter `σ²` gives length weight `σ`;
no radius bound involving `σ` is assumed. The actual endpoint has orientation
`(b*a)⁻¹*(a*b)`. -/
theorem exists_intrinsicShortLoop_inverse_product_weighted_control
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
    let d := intrinsicShortLoopMul g hEnorm p hloc b a (by simpa only [add_comm] using hab)
    let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
    ∃ di k : IntrinsicShortLoop g hEnorm p R,
      ‖(di : E)‖ = ‖(d : E)‖ ∧
      intrinsicShortLoopDeck g hEnorm p hloc d di = 0 ∧
      intrinsicShortLoopDeck g hEnorm p hloc di d = 0 ∧
      (k : E) = intrinsicShortLoopDeck g hEnorm p hloc di c ∧
      intrinsicShortLoopDeck g hEnorm p hloc d k = (c : E) ∧
      m k ≤ 220 * m a * m b ∧ m k ≤ (1 / 4 : ℝ) * min (m a) (m b) := by
  dsimp only
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  let d := intrinsicShortLoopMul g hEnorm p hloc b a (by simpa only [add_comm] using hab)
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let δ := fun z => ‖(A z).toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  let mK := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric K
  have hm (z : IntrinsicShortLoop g hEnorm p R) : m z = max (δ z) (σ * ‖(z : E)‖) := by
    simp only [m, intrinsicShortLoopSize, Real.sqrt_sq hσ.le, A, δ]
  have hmono (z : IntrinsicShortLoop g hEnorm p R) : mK z ≤ m z := by
    dsimp only [mK, m, intrinsicShortLoopSize]
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hKσ) (norm_nonneg _))
  obtain ⟨di, k, hdi, hddi, hdid, hk, hdkc, hmkK, _⟩ :=
    exists_intrinsicShortLoop_inverse_product_control
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad a b hab
      hbudget ((hmono a).trans ha) ((hmono b).trans hb)
  have hdn : ‖(d : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ := by
    simpa only [add_comm] using intrinsicShortLoopMul_norm_le g hEnorm p hloc b a
      (by simpa only [add_comm] using hab)
  have hdib : ‖(di : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ := hdi.le.trans hdn
  have hp := norm_intrinsicShortLoop_inverse_product_le
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad a b di hab
      hdib hdid (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
  change ‖intrinsicShortLoopDeck g hEnorm p hloc di c‖ ≤
    2 * (δ a * ‖(b : E)‖ + δ b * ‖(a : E)‖ +
      1080 * K * ‖(a : E)‖ * ‖(b : E)‖ * (‖(a : E)‖ + ‖(b : E)‖)) at hp
  change (k : E) = intrinsicShortLoopDeck g hEnorm p hloc di c at hk
  rw [← hk] at hp
  have hps : σ * ‖(k : E)‖ ≤
      2 * (δ a * (σ * ‖(b : E)‖) + δ b * (σ * ‖(a : E)‖) +
        1080 * (σ * ‖(a : E)‖) * (σ * ‖(b : E)‖) *
          (σ * ‖(a : E)‖ + σ * ‖(b : E)‖)) := by
    calc
      _ ≤ σ * (2 * (δ a * ‖(b : E)‖ + δ b * ‖(a : E)‖ +
          1080 * K * ‖(a : E)‖ * ‖(b : E)‖ * (‖(a : E)‖ + ‖(b : E)‖))) :=
        mul_le_mul_of_nonneg_left hp hσ.le
      _ ≤ σ * (2 * (δ a * ‖(b : E)‖ + δ b * ‖(a : E)‖ +
          1080 * σ ^ 2 * ‖(a : E)‖ * ‖(b : E)‖ * (‖(a : E)‖ + ‖(b : E)‖))) := by
        gcongr
      _ = _ := by ring
  have hma : 0 ≤ m a := intrinsicShortLoopSize_nonneg g hEnorm p hloc G e ho hmetric _ a
  have hmb : 0 ≤ m b := intrinsicShortLoopSize_nonneg g hEnorm p hloc G e ho hmetric _ b
  have hda : δ a ≤ m a := (le_max_left _ _).trans_eq (hm a).symm
  have hdb : δ b ≤ m b := (le_max_left _ _).trans_eq (hm b).symm
  have hxa : σ * ‖(a : E)‖ ≤ m a := (le_max_right _ _).trans_eq (hm a).symm
  have hyb : σ * ‖(b : E)‖ ≤ m b := (le_max_right _ _).trans_eq (hm b).symm
  have hxy : σ * ‖(a : E)‖ + σ * ‖(b : E)‖ ≤ (2 : ℝ) / 1000 := by linarith
  have hlen : σ * ‖(k : E)‖ ≤ 9 * m a * m b := by
    calc
      _ ≤ 2 * (δ a * (σ * ‖(b : E)‖) + δ b * (σ * ‖(a : E)‖) +
          1080 * (σ * ‖(a : E)‖) * (σ * ‖(b : E)‖) *
            (σ * ‖(a : E)‖ + σ * ‖(b : E)‖)) := hps
      _ ≤ 2 * (m a * m b + m b * m a + 1080 * m a * m b * (2 / 1000)) := by
        gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hma hmb]
  have hrot : δ k ≤ 220 * m a * m b := by
    calc
      _ ≤ mK k := le_max_left _ _
      _ ≤ 220 * mK a * mK b := hmkK
      _ ≤ _ := by
        have hmaK := intrinsicShortLoopSize_nonneg g hEnorm p hloc G e ho hmetric K a
        have hmbK := intrinsicShortLoopSize_nonneg g hEnorm p hloc G e ho hmetric K b
        gcongr <;> exact hmono _
  have hmk : m k ≤ 220 * m a * m b := by
    rw [hm]
    exact max_le hrot (hlen.trans (by nlinarith [mul_nonneg hma hmb]))
  refine ⟨di, k, hdi, hddi, hdid, hk, hdkc, hmk, ?_⟩
  change m k ≤ (1 / 4 : ℝ) * min (m a) (m b)
  rcases le_total (m a) (m b) with hab' | hba'
  · rw [min_eq_left hab']
    calc
      m k ≤ 220 * m a * m b := hmk
      _ ≤ 220 * m a * (1 / 1000) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := by nlinarith
  · rw [min_eq_right hba']
    calc
      m k ≤ 220 * m a * m b := hmk
      _ = 220 * m b * m a := by ring
      _ ≤ 220 * m b * (1 / 1000) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ ≤ _ := by nlinarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
