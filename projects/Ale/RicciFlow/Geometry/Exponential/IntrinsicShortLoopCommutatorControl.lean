/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorTranslation
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorRotation
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopSize

/-! # Contracting actual restricted commutators

Actual inverse and product witnesses are constructed from the geometric loop
APIs. Rotation and curvature-scaled displacement contract together for small
input sizes, with every restricted-composition margin retained explicitly.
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

private theorem combined_commutator_bound {da db dk x y z : ℝ}
    (hda : 0 ≤ da) (hdb : 0 ≤ db) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : max da x ≤ 1 / 1000) (hb : max db y ≤ 1 / 1000)
    (hp : z ≤ 2 * (da * y + db * x + 1080 * x * y * (x + y)))
    (hr : dk ≤ 2 * da * db + 216 * x * y + 108 * (x + y) * z) :
    max dk z ≤ 220 * max da x * max db y := by
  let A := max da x
  let B := max db y
  have hA : 0 ≤ A := hda.trans (le_max_left _ _)
  have hB : 0 ≤ B := hdb.trans (le_max_left _ _)
  have hdaA : da ≤ A := le_max_left _ _
  have hdbB : db ≤ B := le_max_left _ _
  have hxA : x ≤ A := le_max_right _ _
  have hyB : y ≤ B := le_max_right _ _
  have hxy : x + y ≤ (2 : ℝ) / 1000 := by linarith
  have hzb : z ≤ 9 * A * B := by
    calc
      _ ≤ 2 * (da * y + db * x + 1080 * x * y * (x + y)) := hp
      _ ≤ 2 * (A * B + B * A + 1080 * A * B * (2 / 1000)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hA hB]
  have hrb : dk ≤ 220 * A * B := by
    calc
      _ ≤ 2 * da * db + 216 * x * y + 108 * (x + y) * z := hr
      _ ≤ 2 * A * B + 216 * A * B + 108 * (2 / 1000) * (9 * A * B) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hA hB]
  exact max_le hrb (hzb.trans (by nlinarith [mul_nonneg hA hB]))

/-- Small actual rotation and curvature-scaled length produce a contracting
actual restricted commutator, with its inverse and endpoint witnesses constructed.
The orientation is `(b*a)⁻¹*(a*b)`, as in the preceding two geometric estimates. -/
theorem exists_intrinsicShortLoop_inverse_product_control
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
    (a b : IntrinsicShortLoop g hEnorm p R) (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hbudget : 10 * (‖(a : E)‖ + ‖(b : E)‖) < R)
    (ha : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric K a ≤ 1 / 1000)
    (hb : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric K b ≤ 1 / 1000) :
    let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
    let d := intrinsicShortLoopMul g hEnorm p hloc b a (by simpa only [add_comm] using hab)
    let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric K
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
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric K
  let σ := Real.sqrt K
  have hσ : 0 ≤ σ := Real.sqrt_nonneg K
  have hσsq : σ ^ 2 = K := Real.sq_sqrt hK.le
  have hcn : ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ :=
    intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
  have hdn : ‖(d : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ := by
    simpa only [add_comm] using intrinsicShortLoopMul_norm_le g hEnorm p hloc b a
      (by simpa only [add_comm] using hab)
  obtain ⟨di, hdi, _, hddi, hdid⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc d (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
  have hdib : ‖(di : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ := hdi.le.trans hdn
  have hdic : ‖(di : E)‖ + ‖(c : E)‖ < R := by
    linarith [norm_nonneg (a : E), norm_nonneg (b : E)]
  let k := intrinsicShortLoopMul g hEnorm p hloc di c hdic
  have hdkc : intrinsicShortLoopDeck g hEnorm p hloc d k = (c : E) :=
    intrinsicShortLoopDeck_inverse_comp g hEnorm p hloc di d hddi (by
      linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
  have hp := norm_intrinsicShortLoop_inverse_product_le
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad a b di hab
      hdib hdid (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
  change ‖(k : E)‖ ≤ 2 * (δ a * ‖(b : E)‖ + δ b * ‖(a : E)‖ +
    1080 * K * ‖(a : E)‖ * ‖(b : E)‖ * (‖(a : E)‖ + ‖(b : E)‖)) at hp
  have hr := norm_intrinsicShortLoop_inverse_product_rotation_sub_id_le
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a b di hab hdib hddi hbudget
  change δ k ≤ 2 * δ a * δ b + 216 * K * ‖(a : E)‖ * ‖(b : E)‖ +
    108 * K * (‖(a : E)‖ + ‖(b : E)‖) * ‖(k : E)‖ at hr
  have hps : σ * ‖(k : E)‖ ≤
      2 * (δ a * (σ * ‖(b : E)‖) + δ b * (σ * ‖(a : E)‖) +
        1080 * (σ * ‖(a : E)‖) * (σ * ‖(b : E)‖) *
          (σ * ‖(a : E)‖ + σ * ‖(b : E)‖)) := by
    apply (mul_le_mul_of_nonneg_left hp hσ).trans_eq
    rw [← hσsq]
    ring
  have hrs : δ k ≤ 2 * δ a * δ b +
      216 * (σ * ‖(a : E)‖) * (σ * ‖(b : E)‖) +
      108 * (σ * ‖(a : E)‖ + σ * ‖(b : E)‖) * (σ * ‖(k : E)‖) := by
    apply hr.trans_eq
    rw [← hσsq]
    ring
  have hmk : m k ≤ 220 * m a * m b :=
    combined_commutator_bound (norm_nonneg _) (norm_nonneg _) (by positivity)
      (by positivity) (by positivity) ha hb hps hrs
  have hmna : 0 ≤ m a := intrinsicShortLoopSize_nonneg g hEnorm p hloc G e ho hmetric K a
  have hmnb : 0 ≤ m b := intrinsicShortLoopSize_nonneg g hEnorm p hloc G e ho hmetric K b
  refine ⟨di, k, hdi, hddi, hdid, rfl, hdkc, hmk, ?_⟩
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
