/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopGapRadius

/-! # Dimension-uniform actual short-loop rotation gap

The accuracy parameter is chosen before the model, manifold, metric, point,
curvature, chart, frame or diameter bound. All actual density, controlled
closure and commutator-vanishing dependencies are discharged.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
universe u v w
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual short-loop rotation gap has constants selected using dimension
and the target accuracy alone. The remaining radius assumptions are explicit
scale inequalities in the
original curvature K and exponential chart R; all frame hypotheses are the
actual radial-frame producer's contract. -/
theorem exists_uniform_intrinsicShortLoop_rotation_gap (n : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 4000) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
        (H : Type v) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
        (_ : Module.finrank ℝ E = n)
      (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
      {K : ℝ} (_ : 0 < K)
      (_ : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g p v w| ≤ K) (p : M)
      {R : ℝ} (_ : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
      (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
        (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
      (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
      (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
      (_ : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
        (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
      (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
      (_ : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
        let Z := (LeviCivita G) (fun y => e y w) x
            ((NormedSpace.fromTangentSpace x).symm X)
        Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
      (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
        G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
      (_ : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
      (_ : ∀ y ∈ Metric.ball (0 : E) R, ∀ v : E,
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner y v v ∧ G.inner y v v ≤ 2 * ‖v‖ ^ 2)
      (_ : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
        (fun s => e (s • x) w) univ t = 0)
      {D : ℝ} (_ : 0 < D)
      (_ : ∀ q : M, Manifold.riemannianEDist I p q ≤ ENNReal.ofReal D),
      let N := LinearIsometryEquiv.nestedApproximationCount n (η / 2)
      let L := 2 * (64 : ℝ) ^ N * D
      20 * L < R → K * L ^ 2 ≤ η ^ 2 →
      ∃ ρ : ℝ, 0 < ρ ∧ 128 * D ≤ ρ ∧ ρ ≤ L ∧ 20 * ρ < R ∧ K * ρ ^ 2 ≤ η ^ 2 ∧
        ∃ d : ℕ, d ≤ 5 ^ (n ^ 2 + n) ∧
            ∀ a : IntrinsicShortLoop g hEnorm p R, ‖(a : E)‖ < ρ →
              ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
                  ContinuousLinearMap.id ℝ E‖ < 1 / 1000 →
              ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
                  ContinuousLinearMap.id ℝ E‖ < θ ∧
              ∀ b : IntrinsicShortLoop g hEnorm p R, ‖(b : E)‖ < ρ →
              ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b).toContinuousLinearMap -
                    ContinuousLinearMap.id ℝ E‖ < 1 / 1000 →
                  ∀ k, IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b d k →
                    (k : E) = 0 := by
  obtain ⟨η, hη, hηsmall, hscale⟩ := exists_shortLoop_rotation_gap_scale.{u}
    n (5 ^ (n ^ 2 + n)) hθ
  refine ⟨η, hη, hηsmall, ?_⟩
  intro E _ _ _ _ H _ I _ M _ _ _ _ _ _ _ _ _ _ hn
    g hEnorm K hK hsec p R hR hloc G e he ho hframe hmetric he0 hcomp hrad D hD hdist
  subst n
  exact exists_intrinsicShortLoop_rotation_gap_radius
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric he0 hcomp hrad hη hηsmall
    hθ hθsmall hD hdist
    (hscale E (stdOrthonormalBasis ℝ E).repr)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
