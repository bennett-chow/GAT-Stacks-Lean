/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardShiLeavesProof

/-! # hLim general-`n` port, row 22: the interior Shi statements in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147.
Plan `the project notes`, §2 row 22 (conventions §3).

Add-only `…Gen n` siblings of the six statements of the `CentredForwardInteriorShi`
producer: the consumer `CentredForwardInteriorShiStatement`
(`CentredForwardExtensionShiftedProof.lean`), its children `CentredForwardShiInputStatement`
and `CentredForwardCoordinateShiStatement` (`CentredForwardInteriorShiProof.lean`), and the
leaves `CentredPastCurvDerivBoundStatement`, `CentredPastChartBallStatement`,
`CentredTwoSidedCoordinateShiStatement` (`CentredForwardShiLeavesProof.lean`).

Each Gen statement is the n=4 one with the model `ℝ⁴` replaced by `ℝⁿ`,
`Module.finrank ℝ E = 4` by `Module.finrank ℝ E = n`, and the Gen premise `2 ≤ n` (the
convention of `CentredSplitStaticEntropyLimitStatementGen`). The `_four` bridges identify the
Gen statements at `n = 4` with the n=4 ones. The n=4 files are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The statements -/

/-- **Row 21/22 consumer: interior Shi bounds on the centred forward window, in dimension
`n`.** Sibling of `CentredForwardInteriorShiStatement` (model `ℝⁿ`, `finrank E = n`, with
the Gen premise `2 ≤ n`). Rows regular on `[sᵢ - 1, sᵢ + 1]`, charts, past `C^q`
convergence, and a uniform `|Rm|` bound at chart images for `t ∈ [0, 1/2]`: then the
coordinate coefficients have uniformly bounded derivatives of every order on a forward
window. Proved below for every `n` (`centredForwardInteriorShiGen`). -/
def CentredForwardInteriorShiStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
    [IsManifold (𝓡 n) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 n) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  (∀ K : Set Limit, IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
    ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (s i + t)) (chart i x) ≤
        C) →
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ θ : ℝ, 0 < θ ∧ ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ v ∈ Icc 0 θ ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
        ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) v‖ ≤
          C

/-- **Child A in dimension `n`: the Shi input on uniform row balls.** Sibling of
`CentredForwardShiInputStatement` (model `ℝⁿ`). The n=4 docstring's argument uses only that
`chart i` maps between manifolds of equal dimension, here `n = finrank E`. -/
def CentredForwardShiInputStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
    [IsManifold (𝓡 n) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 n) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  (∀ K : Set Limit, IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
    ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (s i + t)) (chart i x) ≤
        C) →
  ∀ K : Set Limit, IsCompact K →
    ∃ η ρ Λ : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < ρ ∧ 0 < Λ ∧ ∀ᶠ i in atTop, ∀ x ∈ K,
      ∀ σ ∈ Icc (s i - η) (s i + η), ∀ y : (X i).data.M,
        riemannianEDistOf (I := 𝓘(ℝ, E)) ((X i).data.S.base.metric (s i - η)) (chart i x) y ≤
            ENNReal.ofReal ρ →
          RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric σ) y ≤ Λ

/-- **Child B in dimension `n`: covariant bounds give coefficient bounds** (Hamilton,
Amer. J. Math. 117 (1995), §2, any dimension). Sibling of
`CentredForwardCoordinateShiStatement` (model `ℝⁿ`). -/
def CentredForwardCoordinateShiStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
    [IsManifold (𝓡 n) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 n) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  (∀ K : Set Limit, IsCompact K → ∃ θ : ℝ, 0 < θ ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) θ,
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) (X i).data.S m (s i + t)
        (chart i x)) ≤ C) →
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ θ : ℝ, 0 < θ ∧ ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ v ∈ Icc 0 θ ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
        ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) v‖ ≤
          C

/-- **Past curvature derivative bounds at chart images, in dimension `n`.** Sibling of
`CentredPastCurvDerivBoundStatement` (model `ℝⁿ`): the past `C^{m+2}` convergence bounds
every `|∇^m Rm|` at chart images on a past window. Proved in
`HLimGenShiPastCurv.lean` from the generic jet bound `ChartCurvDerivJetBoundStatement`. -/
def CentredPastCurvDerivBoundStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
    [IsManifold (𝓡 n) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 n) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  ∀ K : Set Limit, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ x ∈ K, ∀ t ∈ Icc (-η) 0,
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) (X i).data.S m (s i + t)
        (chart i x)) ≤ C

/-- **Past ball capture in dimension `n`.** Sibling of `CentredPastChartBallStatement`
(model `ℝⁿ`): uniform past row balls about chart images of a compact `K` lie in the chart
image of a larger compact `K''`. Proved in `HLimGenShiPastBall.lean` from the generic
capture `RicciFlow.Geometry.chartBallCapture'` (any dimension `d = finrank E`). -/
def CentredPastChartBallStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
    [IsManifold (𝓡 n) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 n) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  ∀ K : Set Limit, IsCompact K → ∃ K'' : Set Limit, IsCompact K'' ∧
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ x ∈ K,
      ∀ y : (X i).data.M,
        riemannianEDistOf (I := 𝓘(ℝ, E)) ((X i).data.S.base.metric (s i - η)) (chart i x) y ≤
            ENNReal.ofReal ρ →
          ∃ z ∈ K'', chart i z = y

/-- **Hamilton's coordinate lemma around the convergence time, in dimension `n`.** Sibling
of `CentredTwoSidedCoordinateShiStatement` (model `ℝⁿ`). Proved in
`HLimGenShiTwoSided.lean` from `hamiltonChartMetricDerivativeNoInj` (any dimension). -/
def CentredTwoSidedCoordinateShiStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
    [IsManifold (𝓡 n) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 n) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  (∀ K : Set Limit, IsCompact K → ∃ θ : ℝ, 0 < θ ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ x ∈ K, ∀ t ∈ Icc (-θ) θ,
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) (X i).data.S m (s i + t)
        (chart i x)) ≤ C) →
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ θ : ℝ, 0 < θ ∧ ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ v ∈ Icc 0 θ ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
        ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) v‖ ≤
          C

/-! ## Bridges to dimension four -/

/-- At `n = 4` the Gen statement is `CentredForwardInteriorShiStatement`. -/
theorem centredForwardInteriorShiStatementGen_four :
    CentredForwardInteriorShiStatementGen.{u} E 4 ↔ CentredForwardInteriorShiStatement.{u} E :=
  ⟨fun h hd => h hd (by norm_num), fun h hd _ => h hd⟩

/-- At `n = 4` the Gen statement is `CentredForwardShiInputStatement`. -/
theorem centredForwardShiInputStatementGen_four :
    CentredForwardShiInputStatementGen.{u} E 4 ↔ CentredForwardShiInputStatement.{u} E :=
  ⟨fun h hd => h hd (by norm_num), fun h hd _ => h hd⟩

/-- At `n = 4` the Gen statement is `CentredForwardCoordinateShiStatement`. -/
theorem centredForwardCoordinateShiStatementGen_four :
    CentredForwardCoordinateShiStatementGen.{u} E 4 ↔ CentredForwardCoordinateShiStatement.{u} E :=
  ⟨fun h hd => h hd (by norm_num), fun h hd _ => h hd⟩

/-- At `n = 4` the Gen statement is `CentredPastCurvDerivBoundStatement`. -/
theorem centredPastCurvDerivBoundStatementGen_four :
    CentredPastCurvDerivBoundStatementGen.{u} E 4 ↔ CentredPastCurvDerivBoundStatement.{u} E :=
  ⟨fun h hd => h hd (by norm_num), fun h hd _ => h hd⟩

/-- At `n = 4` the Gen statement is `CentredPastChartBallStatement`. -/
theorem centredPastChartBallStatementGen_four :
    CentredPastChartBallStatementGen.{u} E 4 ↔ CentredPastChartBallStatement.{u} E :=
  ⟨fun h hd => h hd (by norm_num), fun h hd _ => h hd⟩

/-- At `n = 4` the Gen statement is `CentredTwoSidedCoordinateShiStatement`. -/
theorem centredTwoSidedCoordinateShiStatementGen_four :
    CentredTwoSidedCoordinateShiStatementGen.{u} E 4 ↔
      CentredTwoSidedCoordinateShiStatement.{u} E :=
  ⟨fun h hd => h hd (by norm_num), fun h hd _ => h hd⟩

end RicciFlow.Bamler.Structure
