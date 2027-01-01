/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.FiniteNormalizedParallelCover
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionLieCoframe

/-! # Original almost-flat curvature produces an equivariant weak Lie coframe

A dimension and requested bracket bound choose the curvature-diameter threshold
before the manifold or metric. The actual canonical finite normal cover carries
one quantitative equivariant Lie coframe on its normalized pullback parallelism.
No scalar estimate, limiting object or iteration is supplied as an input.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.SmoothRiemannianMetric
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Analysis.Sobolev
universe v w
section MetricFiberInstances
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem torsion_norm_eq_sum_inner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : SmoothOrthonormalParallelism I M κ) (x : M) :
    Geometry.Hodge.Frame.orderedTorsionNorm P.metric P.connection P.frame x =
      Real.sqrt (∑ i, ∑ j, P.metric.inner x
        (P.connection.torsion x (P.frame i x) (P.frame j x))
        (P.connection.torsion x (P.frame i x) (P.frame j x))) := by
  have he (v : TangentSpace I x) :
      P.metric.inner x v v = ∑ i, (P.metric.inner x v (P.frame i x)) ^ 2 := by
    calc
      _ = P.metric.inner x (∑ i, P.metric.inner x v (P.frame i x) • P.frame i x) v := by
        rw [Geometry.Hodge.Frame.sum_inner_smul_eq P.metric P.frame P.isFrame P.orthonormal]
      _ = _ := by
        simp only [map_sum, sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [P.metric.symm x (P.frame i x) v, pow_two]
  unfold Geometry.Hodge.Frame.orderedTorsionNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact (he _).symm

private theorem coframe_bound_mono
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace E]
    (P : SmoothOrthonormalParallelism I M κ) (μ : Measure E) {a b C : ℝ}
    (h : P.HasQuantitativeEquivariantLieCoframe μ a C) (hab : a ≤ b) :
    P.HasQuantitativeEquivariantLieCoframe μ b C := by
  obtain ⟨B, hB, hJac, hnorm, omega, hweak, hmetric, hsym⟩ := h
  exact ⟨B, hB, hJac, hnorm.trans hab, omega, hweak, hmetric, hsym⟩

private local instance (n : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance (n : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩

-- Keeping the scalar constant as a parameter avoids reducing its measure construction
-- while elaborating the dependent canonical-cover witnesses.
private theorem finite_lie_coframe_cover_aux
    (n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (p : ℝ≥0) (hp : NNReal.HolderConjugate (n : ℝ≥0) p) (hpR : 1 < (p : ℝ))
    (S₀ : ℝ) (hSpos : 0 < S₀)
    (hS₀ : modelSobolevEnergyConstant (EuclideanSpace ℝ (Fin n)) 1 p = S₀) :
    ∃ ζ > 0,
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
          S.HasQuantitativeLieComponentParallelism J htrans (EuclideanSpace.basisFun (Fin n) ℝ)
            z₀ g (4 * (LinearIsometryEquiv.nestedApproximationCount n (3 / 4000) : ℝ) * D)
            hB ε := by
  classical
  let C₀ : ℝ := 16 * 24 ^ n
  have hthreshold := Geometry.Hodge.Frame.exists_pos_coframe_iteration_threshold n C₀ S₀ p
  let d := Classical.choose hthreshold
  have hd : 0 < d := (Classical.choose_spec hthreshold).1
  let δ := min d (ε / 2)
  have hδ : 0 < δ := lt_min hd (by positivity)
  have hsmallIteration := (Classical.choose_spec hthreshold).2 δ hδ.le (min_le_left _ _)
  have hinitial := exists_uniform_finite_normalized_parallel_cover n hn hδ
  let ζ := Classical.choose hinitial
  have hζ : 0 < ζ := (Classical.choose_spec hinitial).1
  have hcover := (Classical.choose_spec hinitial).2
  refine ⟨ζ, hζ, ?_⟩
  intro H instH I instIB M instM instChart instMan instT2 instComp
    instConn g K hK hsec D hD hdiam hsmall
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace I : M → Type _) :=
        ⟨g.inner, g.contMDiff, (isMetricNorm_of_riemannianBundle g).inner_eq⟩
  have hc := hcover p hp H I M g hK hsec hD hdiam hsmall
  rcases hc with ⟨J, hJ, hcard, S, htrans, z₀, hconn, hcomp, hB, hnorm⟩
  let := hJ
  refine ⟨J, hJ, hcard, S, htrans, z₀, hconn, hcomp, hB, ?_⟩
  let hcovering := (S.reduction_connected_component_cover J htrans z₀).2.2.2.1
  let := coveringChartedSpace (H := H) hcovering.isLocalHomeomorph
  let := covering_isManifold hcovering.isLocalHomeomorph I
  let : CompactSpace (connectedComponent z₀) := hcomp
  let : MeasurableSpace (connectedComponent z₀) := borel _
  let : BorelSpace (connectedComponent z₀) := ⟨rfl⟩
  rcases hnorm with ⟨P, hP, hmetric, hframe, hflat, hdiamQ, htor, hsym, hgap, hsob⟩
  unfold FiberBundle.SmoothCoframeAtlas.HasQuantitativeLieComponentParallelism
  refine ⟨P, hP, hmetric, hframe, hflat, hdiamQ, hsym, ?_⟩
  let Q := P.normalize _ hB
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
  obtain ⟨ht, h1, h2, h3, h4⟩ := hsmallIteration
  have hgapQ : ∀ f : C^∞⟮I, connectedComponent z₀; ℝ⟯,
      let ν := Integral.Measure.riemannianVolumeMeasure I (connectedComponent z₀) Q.metric
      (∫ x, ‖f x - ⨍ y, f y ∂ν‖ ^ 2 ∂ν) ≤
        C₀ * ∫ x, Geometry.Operator.normGradSqFun Q.metric f x ∂ν := by
    simpa only [finrank_euclideanSpace_fin] using hgap
  have hsobQ : ∀ f : C^∞⟮I, connectedComponent z₀; ℝ⟯,
      let ν := Integral.Measure.riemannianVolumeMeasure I (connectedComponent z₀) Q.metric
      let ν₁ := (ν Set.univ)⁻¹ • ν
      (∫ x, ‖f x‖ ^ (2 * (p : ℝ)) ∂ν₁) ^ (p : ℝ)⁻¹ ≤
        S₀ * ((∫ x, ‖f x‖ ^ 2 ∂ν₁) +
          ∫ x, Geometry.Operator.normGradSqFun Q.metric f x ∂ν₁) := by
    rw [← hS₀]
    exact hsob
  have htorQ (x : connectedComponent z₀) :
      Geometry.Hodge.Frame.orderedTorsionNorm Q.metric Q.connection Q.frame x ≤ δ := by
    rw [torsion_norm_eq_sum_inner Q x]
    exact (htor x).le
  have hactual := exists_equivariant_lie_coframe_of_small_parallelism
    (μ := MeasureTheory.volume) Q ⟨z₀, mem_connectedComponent⟩
    (show 0 ≤ C₀ by positivity)
    hSpos.le hpR
    hδ.le ht (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2) hgapQ hsobQ htorQ
  dsimp only at hactual
  simp only [finrank_euclideanSpace_fin, Fintype.card_fin,
    show (4 : ℝ) * (1 / 4) = 1 by norm_num] at hactual
  apply coframe_bound_mono Q volume (a := 2 * δ) ?_
    (by dsimp [δ]; linarith [min_le_right d (ε / 2)])
  exact hactual h1 h2 h3 h4

/-- Original geometric hypotheses produce the same canonical cover, with
arbitrarily small limiting Lie bracket and exact finite deck symmetry. -/
theorem exists_uniform_finite_lie_coframe_cover
    (n : ℕ) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ > 0,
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
          S.HasQuantitativeLieComponentParallelism J htrans (EuclideanSpace.basisFun (Fin n) ℝ)
            z₀ g (4 * (LinearIsometryEquiv.nestedApproximationCount n (3 / 4000) : ℝ) * D)
            hB ε := by
  let p := NNReal.conjExponent (n : ℝ≥0)
  have hp : NNReal.HolderConjugate (n : ℝ≥0) p :=
    NNReal.HolderConjugate.conjExponent (by exact_mod_cast (show 1 < n by omega))
  exact finite_lie_coframe_cover_aux n hn hε p hp hp.symm.coe.lt
    (modelSobolevEnergyConstant (EuclideanSpace ℝ (Fin n)) 1 p)
    (modelSobolevEnergyConstant_pos (EuclideanSpace ℝ (Fin n)) 1 p) rfl

end MetricFiberInstances
end DifferentialGeometry.SmoothRiemannianMetric
