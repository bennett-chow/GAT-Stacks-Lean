/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicFiniteParallelCover
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionNormalizedControl

/-! # A normalized finite parallel cover with dimension-only scalar estimates

Dimension and accuracy choose a single curvature-diameter threshold. The
same actual connected normal cover has its literal normalized pullback metric,
small full torsion, constant orthogonal deck action, and scalar variance and
normalized Sobolev estimates for its own volume. This analytic branch explicitly
uses dimension at least two; dimensions zero and one have a separate flat route.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
open DifferentialGeometry.Topology.Manifold
universe v w
section MetricFiberInstances
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Original almost-flat curvature produces actual normalized geometry and
both initial scalar estimates on one canonical connected normal finite cover.
The threshold is selected before the Sobolev exponent and all geometry. -/
theorem exists_uniform_intrinsic_finite_normalized_parallel_cover
    (n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ > 0,
      ∀ (p : ℝ≥0), NNReal.HolderConjugate n p →
      ∀ (H : Type v) [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
          [I.Boundaryless]
        (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [PseudoEMetricSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [CompleteSpace M] [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : M =>
          TangentSpace I x)]
      (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
      {K : ℝ} (_ : 0 < K)
      (_ : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g p v w| ≤ K)
      {D : ℝ} (_ : 0 < D)
      (_ : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal D),
      K * D ^ 2 < ζ →
      letI : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace I : M → Type _) := ⟨g.inner, g.contMDiff, hEnorm.inner_eq⟩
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
  classical
  let N := LinearIsometryEquiv.nestedApproximationCount n (3 / 4000)
  have hN : (0 : ℝ) < N := by
    exact_mod_cast LinearIsometryEquiv.nestedApproximationCount_pos n (3 / 4000)
  let a := sectionalControlRadius n
  have ha : 0 < a := sectionalControlRadius_pos n
  have hcoverExists := exists_uniform_intrinsic_finite_parallel_cover n hε
  let ζ₀ : ℝ := Classical.choose hcoverExists
  have hζ₀ : 0 < ζ₀ := (Classical.choose_spec hcoverExists).1
  let ζ := min ζ₀ ((a / (10 * (4 * N))) ^ 2)
  have hζ : 0 < ζ := lt_min hζ₀ (sq_pos_of_pos (by positivity))
  refine ⟨ζ, hζ, ?_⟩
  intro p hp H instH I instIB M instM instChart instMan instT2 instSig instComp
    instConn instPseudo instRB instRM instComplete instCont g hEnorm K hK hsec D hD hdiam hsmall
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simp only [finrank_euclideanSpace_fin]; omega⟩
  have hcover := (Classical.choose_spec hcoverExists).2
  let : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace I : M → Type _) := ⟨g.inner, g.contMDiff, hEnorm.inner_eq⟩
  have hcoverHere := hcover H I M g hEnorm hK hsec hD hdiam
    (hsmall.trans_le (min_le_left _ _))
  let J := Classical.choose hcoverHere
  have hJ : Finite J := (Classical.choose_spec hcoverHere).1
  let := hJ
  have hcard := (Classical.choose_spec hcoverHere).2.1
  have hSExists := (Classical.choose_spec hcoverHere).2.2
  let S := Classical.choose hSExists
  have htExists := Classical.choose_spec hSExists
  let htrans := Classical.choose htExists
  have hzExists := Classical.choose_spec htExists
  let z₀ := Classical.choose hzExists
  have hz := Classical.choose_spec hzExists
  have hB : 0 < 4 * (N : ℝ) * D := by positivity
  have hrad : 10 * (4 * (N : ℝ) * D) ≤ a / Real.sqrt K := by
    have hsq : K * D ^ 2 < (a / (10 * (4 * N))) ^ 2 :=
      hsmall.trans_le (min_le_right _ _)
    have hs : Real.sqrt (K * D ^ 2) < a / (10 * (4 * N)) :=
      (Real.sqrt_lt (by positivity) (by positivity)).mpr hsq
    rw [Real.sqrt_mul hK.le, Real.sqrt_sq hD.le] at hs
    have hh := (lt_div_iff₀ (show 0 < 10 * (4 * (N : ℝ)) by positivity)).mp hs
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hK)).mpr
    nlinarith
  refine ⟨J, hJ, hcard, S, htrans, z₀, hz.1, hz.2.1, hB, ?_⟩
  apply S.hasNormalizedComponentParallelism_of_control J htrans
    (EuclideanSpace.basisFun (Fin n) ℝ) z₀ g hB hK hsec
  · simpa only [finrank_euclideanSpace_fin] using hrad
  · simpa only [finrank_euclideanSpace_fin] using hp
  · exact hz.2.2

end MetricFiberInstances
end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
