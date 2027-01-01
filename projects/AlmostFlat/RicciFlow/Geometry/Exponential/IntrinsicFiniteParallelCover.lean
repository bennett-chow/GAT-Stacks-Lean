/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicFiniteInitialization
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionControl

/-! # Actual finite parallel-frame cover from sectional almost flatness

Dimension and desired normalized torsion choose the curvature-diameter
threshold before the original manifold. The actual connected finite normal
cover carries the literal pullback metric, a smooth global orthonormal
parallel frame and flat connection, and constant orthogonal deck action.
The full ordered torsion times one common dimensional diameter bound is
small. The positive-dimensional Euclidean model remains explicit.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
open DifferentialGeometry.Topology.Manifold
universe v w
section MetricFiberInstances
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Actual curvature pinching constructs the same connected finite normal
cover, smooth flat parallelism, original pullback metric, controlled diameter,
small full torsion and constant orthogonal deck action. Dimension and accuracy
precede all manifold data in the threshold choice. -/
theorem exists_uniform_intrinsic_finite_parallel_cover (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ > 0,
      ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
        (H : Type v) [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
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
        S.HasControlledComponentParallelism J htrans (EuclideanSpace.basisFun (Fin n) ℝ)
          z₀ g (4 * (LinearIsometryEquiv.nestedApproximationCount n (3 / 4000) : ℝ) * D) ε := by
  classical
  let N := LinearIsometryEquiv.nestedApproximationCount n (3 / 4000)
  have hN : (0 : ℝ) < N := by
    exact_mod_cast LinearIsometryEquiv.nestedApproximationCount_pos n (3 / 4000)
  have hinitExists := exists_uniform_intrinsic_flat_metric_connection n
    (show 0 < ε / (4 * N) by positivity)
  let ζ : ℝ := Classical.choose hinitExists
  have hζ : 0 < ζ := (Classical.choose_spec hinitExists).1
  refine ⟨ζ, hζ, ?_⟩
  intro hn H instH I instIB M instM instChart instMan instT2 instSig instComp
    instConn instPseudo instRB instRM instComplete instCont g hEnorm K hK hsec D hD hdiam hsmall
  have hinit := (Classical.choose_spec hinitExists).2
  let : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace I : M → Type _) := ⟨g.inner, g.contMDiff, hEnorm.inner_eq⟩
  have hinitHere := hinit H I M g hEnorm hK hsec hD hdiam hsmall
  let J := Classical.choose hinitHere
  have hJ : Finite J := (Classical.choose_spec hinitHere).1
  let := hJ
  have hcard := (Classical.choose_spec hinitHere).2.1
  have hSExists := (Classical.choose_spec hinitHere).2.2
  let S := Classical.choose hSExists
  have htrans := (Classical.choose_spec hSExists).1
  have hDExists := (Classical.choose_spec hSExists).2
  have hD₀Exists := Classical.choose_spec hDExists
  have hDprops := Classical.choose_spec hD₀Exists
  have heq := hDprops.1
  have htor := hDprops.2.2.2.2
  rw [heq] at htor
  let q : M := Classical.choice inferInstance
  let z₀ : (S.reductionCore J htrans).TotalSpace := ⟨q, (1 : J)⟩
  let hp := (S.reduction_connected_component_cover J htrans z₀).2.2.2.1
  let := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let := covering_isManifold hp.isLocalHomeomorph I
  have hd : ∀ x : M, riemannianEDistOf g x q ≤ ENNReal.ofReal D := by
    intro x
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm]
    exact hdiam x q
  obtain ⟨P, hP, hmetric, hframe, hflat, hdist, hT, hsym⟩ :=
    S.exists_component_parallelism_with_control J htrans (EuclideanSpace.basisFun (Fin n) ℝ)
      z₀ g (fun x v w => (hEnorm.inner_eq x v w).symm) q hD hd
      (by simpa only [EuclideanSpace.basisFun_apply] using htor)
  let := hP
  have hC := S.reduction_connected_component_cover J htrans z₀
  refine ⟨J, hJ, hcard, S, htrans, z₀, hC.2.1, hC.2.2.1, ?_⟩
  unfold FiberBundle.SmoothCoframeAtlas.HasControlledComponentParallelism
  refine ⟨P, hP, hmetric, hframe, hflat, ?_, ?_, hsym⟩
  · intro x y
    apply (hdist x y).trans
    apply ENNReal.ofReal_le_ofReal
    have hsub : Nat.card (S.componentDeckSubgroup J htrans z₀) ≤ Nat.card J :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hle : (Nat.card (S.componentDeckSubgroup J htrans z₀) : ℝ) ≤ N := by
      exact_mod_cast hsub.trans hcard.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hD.le
  · intro z
    have hh := (lt_div_iff₀ (show 0 < 4 * (N : ℝ) by positivity)).mp (hT z)
    convert hh using 1
    ring

end MetricFiberInstances
end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
