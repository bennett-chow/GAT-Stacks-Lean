/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopVanishingDepth
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationGap

/-! # Small rotation and finite-depth vanishing from dense launches

The actual affine-word estimate discharges the orthogonal rotation gap, and
the generation-tree induction proves the commutator vanishing it needs at each
successive stage. The only density input is an actual family of near-translation
launches; no vanishing or closure centrality is assumed.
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

/-- Dense actual near-translation launches force small rotation and one
common finite commutator-vanishing depth on the actual small carrier. The
orthogonal numerical implication comes from the dimension-uniform scale
producer. No commutator vanishing is an input to this theorem. -/
theorem exists_intrinsicShortLoop_vanishing_depth_of_dense_launches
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
    {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ)
    (hbudget : 20 * ρ < R) (hweight : σ * ρ = 1 / 1000)
    {η θ : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1 / 1000) (hKη : K * ρ ^ 2 ≤ η ^ 2)
    (hθ : 0 < θ) (hrotation : 2 * θ + 108 * K * ρ ^ 2 < σ * ρ)
    (hscale : ∀ U : E ≃ₗᵢ[ℝ] E, ∀ d : ℕ, 1 ≤ d →
      d ≤ 5 ^ ((Module.finrank ℝ E) ^ 2 + Module.finrank ℝ E) →
      ‖(ContinuousLinearMap.id ℝ E - U.toContinuousLinearEquiv.toContinuousLinearMap) ^ d‖ ≤
        4 * ((2 : ℝ) ^ d - 1) * (5 * η + 10800 * η ^ 2) →
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < θ)
    (hdense : ∀ v : E, ‖v‖ < ρ / 2 → ∃ a : IntrinsicShortLoop g hEnorm p R,
      ‖(a : E)‖ < ρ ∧
      ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ < η ∧ ‖(a : E) - v‖ ≤ ρ / 8)
    :
    ∃ d : ℕ, d ≤ 5 ^ ((Module.finrank ℝ E) ^ 2 + Module.finrank ℝ E) ∧
      ∀ a : IntrinsicShortLoop g hEnorm p R,
        intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) a < 1 / 1000 →
        ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
          ContinuousLinearMap.id ℝ E‖ < θ ∧
        ∀ b : IntrinsicShortLoop g hEnorm p R,
          intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric (σ ^ 2) b < 1 / 1000 →
          ∀ k, IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b d k →
            (k : E) = 0 := by
  have hηle : η ≤ σ * ρ := by rwa [hweight]
  have hKσ : K ≤ σ ^ 2 := by
    have hh : η ^ 2 ≤ (σ * ρ) ^ 2 := pow_le_pow_left₀ hη.le hηle 2
    have hh' : K * ρ ^ 2 ≤ σ ^ 2 * ρ ^ 2 := by nlinarith [hKη, hh]
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hρ)).mp hh'
  apply exists_intrinsicShortLoop_commutator_vanishing_depth
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hσ hKσ
    hρ hbudget hweight hθ hrotation
  intro d hd hdD b hb hvanish
  exact intrinsicShortLoop_rotation_gap_of_dense_launches
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad
    hσ hρ hbudget hweight hη hηsmall hKη
    (5 ^ ((Module.finrank ℝ E) ^ 2 + Module.finrank ℝ E)) hscale hdense d hd hdD b hb hvanish

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
