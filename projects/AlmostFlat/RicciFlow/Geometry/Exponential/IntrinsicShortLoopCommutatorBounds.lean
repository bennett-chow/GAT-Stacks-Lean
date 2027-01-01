/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopWeightedCommutator
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorRelation

/-! # Quantitative bounds for the actual commutator graph

The existing geometric construction produces an endpoint in the actual
commutator relation. Its uniqueness transfers the same bounds to every
endpoint of that relation. The launch bound supplies the cutoff margin in
length-controlled closure induction.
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

/-- Construct the actual commutator of two loops in the weighted radius
sublevel, with quarter-radius launch control and both size estimates. -/
theorem exists_intrinsicShortLoop_commutator_small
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
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hbudget : 20 * ρ < R) (hweight : σ * ρ ≤ 1 / 1000)
    (a b : IntrinsicShortLoop g hEnorm p R)
    (ha : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) a ≤ σ * ρ)
    (hb : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) b ≤ σ * ρ) :
    let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
    ∃ k : IntrinsicShortLoop g hEnorm p R,
      IsIntrinsicShortLoopCommutator g hEnorm p hloc a b k ∧
      m k ≤ 220 * m a * m b ∧ m k ≤ (1 / 4 : ℝ) * min (m a) (m b) ∧
      ‖(k : E)‖ ≤ ρ / 4 := by
  let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
  have hlength (c : IntrinsicShortLoop g hEnorm p R) : σ * ‖(c : E)‖ ≤ m c := by
    dsimp only [m, intrinsicShortLoopSize]
    rw [Real.sqrt_sq hσ.le]
    exact le_max_right _ _
  have han : ‖(a : E)‖ ≤ ρ := (mul_le_mul_iff_right₀ hσ).mp ((hlength a).trans ha)
  have hbn : ‖(b : E)‖ ≤ ρ := (mul_le_mul_iff_right₀ hσ).mp ((hlength b).trans hb)
  have hab : ‖(a : E)‖ + ‖(b : E)‖ < R := by linarith
  obtain ⟨ai, bi, k, hai, hbi, hl, hr, hbl, hbr, hk, hm, hmin⟩ :=
    exists_intrinsicShortLoop_commutator_weighted_control
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ
      a b hab (by linarith) (ha.trans hweight) (hb.trans hweight)
  refine ⟨k, ⟨hab, by linarith, ai, bi, hai, hbi, hl, hr, hbl, hbr, hk⟩, hm, hmin, ?_⟩
  apply (mul_le_mul_iff_right₀ hσ).mp
  have hh : m k ≤ (1 / 4 : ℝ) * m a :=
    hmin.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hmk := hlength k
  linarith

/-- Every endpoint of the actual commutator graph satisfies the constructed
weighted and quarter-radius bounds, by exact endpoint uniqueness. -/
theorem IsIntrinsicShortLoopCommutator.small_bounds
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
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hbudget : 20 * ρ < R) (hweight : σ * ρ ≤ 1 / 1000)
    {a b k : IntrinsicShortLoop g hEnorm p R}
    (ha : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) a ≤ σ * ρ)
    (hb : intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) b ≤ σ * ρ)
    (hk : IsIntrinsicShortLoopCommutator g hEnorm p hloc a b k) :
    let m := intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2)
    m k ≤ 220 * m a * m b ∧ m k ≤ (1 / 4 : ℝ) * min (m a) (m b) ∧
      ‖(k : E)‖ ≤ ρ / 4 := by
  obtain ⟨l, hl, hb⟩ := exists_intrinsicShortLoop_commutator_small
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ
    hρ hbudget hweight a b ha hb
  have heq : k = l := hk.unique g hEnorm p hloc hl
  exact heq ▸ hb

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
