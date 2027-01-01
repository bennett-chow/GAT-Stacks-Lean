/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicFiniteNormalizedParallelCover

/-! # The normalized finite parallel cover of an explicit compact metric

The supplied metric constructs its own original tangent norm and distance
structures internally, with the original manifold topology. The output keeps
the resulting canonical coframe reduction and connected finite cover explicit.
No ambient distance, norm compatibility, or analytic estimate is an input.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.SmoothRiemannianMetric
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Topology.Manifold
universe v w
section MetricFiberInstances
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A metric-explicit finite-cover initialization, with a dimension-only
curvature threshold and actual normalized scalar estimates. -/
theorem exists_uniform_finite_normalized_parallel_cover
    (n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ > 0,
      ∀ (p : ℝ≥0), NNReal.HolderConjugate n p →
      ∀ (H : Type v) [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
          [I.Boundaryless]
        (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M)
      {K : ℝ} (_ : 0 < K)
      (_ : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g p v w| ≤ K)
      {D : ℝ} (_ : 0 < D)
      (_ : ∀ x y : M, riemannianEDistOf g x y ≤ ENNReal.ofReal D),
      K * D ^ 2 < ζ →
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      letI : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace I : M → Type _) :=
          ⟨g.inner, g.contMDiff, (isMetricNorm_of_riemannianBundle g).inner_eq⟩
      ∃ J : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      ∃ hJ : Finite J,
        letI := hJ
        Nat.card J < LinearIsometryEquiv.nestedApproximationCount n (3 / 4000) ∧
      ∃ S : FiberBundle.SmoothCoframeAtlas I (EuclideanSpace ℝ (Fin n)) (TangentSpace I) M,
      ∃ htrans : ∀ i j x, x ∈ S.domain i → x ∈ S.domain j →
        (S.coframe i x).symm.trans (S.coframe j x) ∈ J,
      ∃ z₀ : (S.reductionCore J htrans).TotalSpace,
        ConnectedSpace (connectedComponent z₀) ∧ CompactSpace (connectedComponent z₀) ∧
        ∃ hB : 0 < 4 * (LinearIsometryEquiv.nestedApproximationCount n (3 / 4000) : ℝ) * D,
          S.HasNormalizedComponentParallelism J htrans (EuclideanSpace.basisFun (Fin n) ℝ)
            z₀ g (4 * (LinearIsometryEquiv.nestedApproximationCount n (3 / 4000) : ℝ) * D)
            hB ε p := by
  have hinit := exists_uniform_intrinsic_finite_normalized_parallel_cover n hn hε
  obtain ⟨ζ, hζ, hinit⟩ := hinit
  refine ⟨ζ, hζ, ?_⟩
  intro p hp H instH I instIB M instM instChart instMan instT2 instComp
    instConn g K hK hsec D hD hdiam hsmall
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace I : M → Type _) := hnorm.isContinuousRiemannianBundle
  let metric : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := metric.toPseudoEMetricSpace
  let : @CompleteSpace M metric.toUniformSpace := (RiemannianMetricComplete.of_compact g).complete
  apply hinit p hp H I M g hnorm hK hsec hD ?_ hsmall
  intro x y
  rw [← riemannianEDistOf_eq_riemannianEDist g hnorm]
  exact hdiam x y

end MetricFiberInstances
end DifferentialGeometry.SmoothRiemannianMetric
