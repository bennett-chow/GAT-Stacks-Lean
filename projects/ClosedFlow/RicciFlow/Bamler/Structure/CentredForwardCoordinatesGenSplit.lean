/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreChartsGenSplit
import RicciFlow.Bamler.Structure.HLimGenChartImageL2
import RicciFlow.Bamler.Structure.CentredFlatCoreForwardC1bcProof
import RicciFlow.Analysis.Heat.EuclideanJetLimits
import RicciFlow.Bamler.Structure.CentredGenSubseq

/-! # The coordinates at the centre slice in dimension `n`, split at the `n = 4` C1 chain

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7128–7129 read at the centre time, after line 7147; the bound
`Lem_splitting_map_HE_control_beyond`, line 6454). Target: child C of job J35,
`CentredForwardCoordinatesStatementGen E n Φ` (`CentredFlatCoreChartsGenSplit.lean:120`), closed
here by `centredForwardCoordinatesGen_of_children` over two general-`n` children.

## The `n = 4` proof DAG (fully proved), and its port

* `centredForwardCoordinates_of_limit` (C over C1; `CentredFlatCoreKidsProof.lean:295`,
  35 lines) and the subsequence lemmas (`:58–109`, 50 lines): ported and proved here,
  `centredForwardCoordinatesGen_of_limit`, `CentredChartsRegularGen.subseq`, ….
* `centredForwardCoordinateLimit_of_children` (C1 over C1a/b/c;
  `CentredFlatCoreA2C1Proof.lean:471`, 18 lines): ported and proved,
  `centredForwardCoordinateLimitGen_of_children` (`exists_subseq_heat_limit` is generic).
* `centredForwardLinearGrowth_of_children` (C1b; `CentredFlatCoreForwardC1bcProof.lean:520`,
  35 lines): ported and PROVED, `centredForwardLinearGrowthGen`, over the proved Gen rows
  `centredPolePStarLinearBoundGen` and `centredChartWindowPStarLinearGen`.
* `centredForwardJointJetBounds_of_L2` (C1a) with `centredWindowCoord_uniformlySmooth`,
  `forwardChartCoord_eventually_contDiffOn`, `centredCoords_smooth_heat`
  (`CentredFlatCoreJetBoundsProof.lean:377–553` without A2a, ~170 lines): open child **C1a**
  `CentredForwardJointJetBoundsStatementGen`; its input `centredChartImageL2Bound_of_children`
  is the PROVED Gen row `centredChartImageL2BoundGen` (`HLimGenChartImageL2.lean:283`).
* `flatWindow_chartMetric_window` (used by C1a; `CentredFlatCoreJetBoundsProof.lean:131–311`,
  ~180 lines): open split point **W** `FlatWindowChartMetricWindowStatementGen` of C1a.
* `centredForwardHeatDefect_of_jetBounds` (C1c over C1a) with its generic calculus section
  (`CentredFlatCoreForwardC1bcProof.lean:57–460`, ~400 lines): open child **C1c**
  `CentredForwardHeatDefectStatementGen`.

All premises of the children are the bundle `CentredSplitRowsGen n Φ` with the charts, exactly
the premises of the proved Gen row `CentredChartImageL2BoundStatementGen`; the unused `n = 4`
premises `WorkingAssumptionStatement E 2` and `2 ≤ n` are dropped (for `n < 2` every
coordinate clause quantifies over `Fin 0`).

*Paper check of the children* (J35: `n = 2` vacuous, `n = 3` limit `ℝ × ℝ²`, fiber always
2-dimensional). The children never use the floor `Φ`, the fiber or the splitting dimension
beyond `k = n - 2` coordinates: C1a is interior parabolic regularity for `∂_t Y = Δ_{g(t)} Y`
in charts from `ℝⁿ` (`parabolicInteriorChartBound` is stated for every chart dimension `d`),
C1c is the chart formula for `Δ_{g}` with `g → δ`, `∂g → 0`, W is bilinear rescaling. Each is
the `n = 4` proof with `Fin 4` replaced by `Fin n` and `Fin 2` by `Fin (n - 2)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Heat.ParabolicInterior
open RicciFlow.Analysis.Heat.EuclideanHeatLinearUniqueness
open RicciFlow.Analysis.Heat.EuclideanJetLimits
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Subsequences, in dimension `n` -/

section Subsequences
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
  {ψ : ℕ → ℕ}

/-- Linear coordinate convergence from `ℝⁿ` passes to subsequences. -/
theorem LinearCoordinatesConvergeGen.subseq {Y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {u : Fin k → EuclideanSpace ℝ (Fin n)} (h : LinearCoordinatesConvergeGen X n k S χ Y u)
    (hψ : StrictMono ψ) :
    LinearCoordinatesConvergeGen (fun i => X (ψ i)) n k (fun i => S (ψ i)) (fun i => χ (ψ i))
      (fun i => Y (ψ i)) u :=
  fun K hK m ε hε => hψ.tendsto_atTop.eventually (h K hK m ε hε)

/-- **The subsequence principle, in dimension `n`.** If every subsequence has a further
subsequence along which the coordinates converge to `⟪u, ·⟫`, the whole sequence does. -/
theorem LinearCoordinatesConvergeGen.of_forall_subseq {Y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {u : Fin k → EuclideanSpace ℝ (Fin n)}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      LinearCoordinatesConvergeGen (fun i => X (ψ (ψ' i))) n k (fun i => S (ψ (ψ' i)))
        (fun i => χ (ψ (ψ' i))) (fun i => Y (ψ (ψ' i))) u) :
    LinearCoordinatesConvergeGen X n k S χ Y u := by
  intro K hK m ε hε
  by_contra hne
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hne)
  obtain ⟨ψ', -, hgood⟩ := h ψ hψ
  obtain ⟨i, hi⟩ := (hgood K hK m ε hε).exists
  exact hbad (ψ' i) hi

end Subsequences

/-! ## The coordinates read in charts from `ℝⁿ` -/

/-- The centred coordinates `B (y - y(p, T))` at the time `T + σ`, read in charts
`χ i : ℝⁿ → M_{φ i}`, as a function of `(σ, x)` (`k` components). The dimension-four form is
`forwardChartCoord` (`forwardChartCoordGen_four`). -/
def forwardChartCoordGen {X : ℕ → ClosedUnitRicciSource.{u} E} {n k : ℕ}
    (B : ℕ → Matrix (Fin k) (Fin k) ℝ) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (T : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M) (i : ℕ) (j : Fin k)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  centredCoordsGen B y T p φ i j (T (φ i) + q.1) (χ i q.2)

/-- At `n = 4`, `k = 2` the Gen chart coordinates are `forwardChartCoord`. -/
theorem forwardChartCoordGen_four {X : ℕ → ClosedUnitRicciSource.{u} E}
    (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (T : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M) :
    forwardChartCoordGen B y T p φ χ = forwardChartCoord B y T p φ χ :=
  rfl

/-! ## The children -/

variable (E) in
/-- **Child C1a (Gen): joint jet bounds on the two-sided window** (interior parabolic
estimates, TeX lines 7128–7129 and 7147). Premises: the row bundle `CentredSplitRowsGen n Φ`
(any floor pack), centred charts `χᵢ : ℝⁿ → M_{φ i}` with flat convergence on `[-1/8, 1/8]`.
The coordinates `(σ, x) ↦ Y(sᵢ + σ, χᵢ x)` are eventually smooth on `(-1/9, 1/9) × B(0, N + 2)`
and have eventually bounded joint derivatives of every order on `[-1/10, 1/10] × B̄(0, N + 1)`.

*Why true.* `Y` is smooth on the band `[sᵢ - δᵢ⁻¹, sᵢ + 1] ⊇ [sᵢ - 100, sᵢ + 1]` and solves
`∂_t Y = Δ_{g(t)} Y` there (a pole shift and a constant matrix of the heat coordinates); the
charts are smooth on `U i ⊇ B̄(0, N + 2)` eventually. The proved Gen row
`centredChartImageL2BoundGen` bounds `∫_{χᵢ(B̄(0, ρ))} Y²` on the window; the chart metric
family is eventually uniformly smooth and elliptic there (W below); the proved core
`parabolicInteriorChartBound` (any chart dimension `d = n = dim E`) gives the bounds.

*Edge cases.* `n < 2`: vacuous (`j : Fin 0`). `n = 3`: one coordinate, charts from `ℝ³`.

*Port.* `centredForwardJointJetBounds_of_L2` with `centredWindowCoord_uniformlySmooth`,
`forwardChartCoord_eventually_contDiffOn`, `centredCoords_smooth_heat`
(`CentredFlatCoreJetBoundsProof.lean:377–553`, without the A2a theorem), `~170` lines over W
and `centredChartImageL2BoundGen`. -/
def CentredForwardJointJetBoundsStatementGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) :
    Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n Φ A X y s p B δ D →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
  CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (1 / 8) →
    ∀ (N : ℕ) (j : Fin (n - 2)),
      (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (forwardChartCoordGen B y s p φ χ i j)
        (Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (N + 2))) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ q ∈ Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (N + 1),
        ‖iteratedFDeriv ℝ k (forwardChartCoordGen B y s p φ χ i j) q‖ ≤ C

variable (E) in
/-- **Split point W of C1a (Gen): the chart metric hypotheses of the interior core, from flat
window convergence.** If the metrics pulled back by charts `χᵢ : ℝⁿ → Mᵢ` converge to the
Euclidean one jointly on `[a, b]`, then on every window `(c - η, c + η) ⊆ [a, b] ∩ [-1, 1]`
the chart metric family based at `Sᵢ + c` is eventually uniformly smooth on
`(-η, η) × B(0, ρ) × ℝⁿ × ℝⁿ` and eventually uniformly elliptic on compacta of
`(-η, η) × B(0, ρ)`.

*Why true.* Bilinear rescaling of the vector slots into the unit balls turns the joint
`C^m` convergence on `[a, b] × K × B̄(0, 1)²` into bounds on `[a, b] × K × ℝⁿ × ℝⁿ`; smoothness
comes from the regular band `[Sᵢ - 1, Sᵢ + 1]` and the charts; ellipticity with constant
`1/2` from the `C⁰` convergence. Nothing depends on the dimension (`n = 0` is trivial).

*Port.* `flatWindow_chartMetric_window` (`CentredFlatCoreJetBoundsProof.lean:131–311`, `~180`
lines; `E4 ↦ ℝⁿ`; `chartMetricFamily_eq_rowMetricCoord_shift` at `:109` also ports). -/
def FlatWindowChartMetricWindowStatementGen (n : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (S : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M) (a b c η ρ : ℝ),
  (∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular) →
  CentredChartsRegularGen X n p U χ → FlatWindowConvergesGen X n S χ a b →
  a ≤ c - η → c + η ≤ b → -1 ≤ c - η → c + η ≤ 1 →
    EventuallyUniformlySmoothOn
        (Ioo (-η) η ×ˢ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ ×ˢ univ))
        (fun i => chartMetricFamily (X i).data.S.base.metric (S i + c) (χ i)) ∧
      ∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ →
        ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop, ∀ q ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤
          chartMetricFamily (X i).data.S.base.metric (S i + c) (χ i) (q.1, q.2, v, v)

variable (E) in
/-- **Child C1b (Gen): uniform linear growth** (`Lem_splitting_map_HE_control_beyond`, TeX
line 6454). Same premises as C1a. One constant `C` bounds `|Y(sᵢ + σ, χᵢ x)| ≤ C (1 + |x|)`
for `σ ∈ [-1/16, 0]`, eventually on each ball. PROVED below (`centredForwardLinearGrowthGen`).
-/
def CentredForwardLinearGrowthStatementGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) :
    Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n Φ A X y s p B δ D →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
  CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (1 / 8) →
    ∃ C : ℝ, ∀ R : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 16 : ℝ) 0,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ∀ j : Fin (n - 2),
        |forwardChartCoordGen B y s p φ χ i j (σ, x)| ≤ C * (1 + ‖x‖)

variable (E) in
/-- **Child C1c (Gen): the Euclidean heat defect tends to zero** (TeX line 7128, `□ y = 0`).
Same premises as C1a. In the charts from `ℝⁿ`, `∂_σ Y - Σₐ ∂ₐ² Y → 0` uniformly on
`[-1/10, 1/10] × B̄(0, R)`.

*Why true.* `∂_σ Y = Δ_{g(sᵢ + σ)} Y = Gᵃᵇ (∂ₐ∂_b Y - Γᶜₐ_b ∂_c Y)` in the chart
(`sliceChartLaplacianFormula`, the heat equation at interior times of the band); flat window
convergence gives `G → δ`, `∂G → 0` uniformly on the window, and C1a bounds `∂Y`, `∂²Y`.
Dimension enters only through the index range `a, b, c : Fin n`.

*Edge cases.* `n < 2`: vacuous (`j : Fin 0`).

*Port.* `centredForwardHeatDefect_of_jetBounds` with the generic calculus section
(`CentredFlatCoreForwardC1bcProof.lean:57–460`, `~400` lines): the filler may prove it over
C1a (`CentredForwardJointJetBoundsStatementGen E n Φ → …`), as at `n = 4`;
`centredForwardCoordinatesGen_of_jetBounds` accepts that form. -/
def CentredForwardHeatDefectStatementGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n Φ A X y s p B δ D →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
  CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (1 / 8) →
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ q ∈ Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ∀ j : Fin (n - 2),
      |fderiv ℝ (forwardChartCoordGen B y s p φ χ i j) q (1, 0) -
        ∑ a, iteratedFDeriv ℝ 2 (forwardChartCoordGen B y s p φ χ i j) q
          ![(0, EuclideanSpace.basisFun (Fin n) ℝ a),
            (0, EuclideanSpace.basisFun (Fin n) ℝ a)]| ≤ ε

variable (E) in
/-- **C1 (Gen): the forward coordinate limit** (compactness, TeX lines 7128–7129 and 7147).
Same premises as C1a. Along a further subsequence the coordinates read in the charts converge
at every slice `sᵢ + σ`, `σ ∈ [-1/16, 0]`, smoothly on compacta to a linear-growth solution `F`
of the Euclidean heat equation on `ℝⁿ`. Proved here over C1a, C1b, C1c. -/
def CentredForwardCoordinateLimitStatementGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) :
    Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n Φ A X y s p B δ D →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
  CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (1 / 8) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : Fin (n - 2) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ j, IsLinearGrowthHeatSolution (-1 / 16) 0 (F j)) ∧
      ∀ σ ∈ Icc (-1 / 16 : ℝ) 0, ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ K, ∀ j,
          ‖iteratedFDeriv ℝ m
            (fun z => forwardChartCoordGen B y s p φ χ (ψ i) j (σ, z) - F j σ z) x‖ ≤ ε

/-! ## C1b, proved -/

/-- **`CentredForwardLinearGrowthStatementGen` (C1b), proved for every `n`.** For `|x| ≤ R`,
`(χᵢ x, sᵢ + σ)` lies in `P*(pᵢ, sᵢ; Λ)` with `Λ = c (1 + |x|) ≤ c (1 + R)`
(`centredChartWindowPStarLinearGen`), so `|Y| ≤ C (1 + Λ) ≤ max C 0 (1 + c) (1 + |x|)`
(`centredPolePStarLinearBoundGen`). Port of `centredForwardLinearGrowth_of_children`. -/
theorem centredForwardLinearGrowthGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) :
    CentredForwardLinearGrowthStatementGen.{u} E n Φ := by
  intro hdim A X y s p B δ D hrows φ hφ U χ hreg hflat
  have hT : ∀ i, splittingStart (s i) (δ i) 1 ≤ s i - 100 :=
    fun i => splittingStart_le_sub_hundred (hrows.tol_pos i) (hrows.tol_le i)
  obtain ⟨C, hC⟩ := centredPolePStarLinearBoundGen n hdim A X y s p B δ hrows.tol_pos
    hrows.tol_tendsto hrows.tol_le hrows.regular hrows.kernel_start hrows.pole_after
    hrows.smooth hrows.heat hrows.entropy_lower hrows.split
  obtain ⟨c, hc⟩ := centredChartWindowPStarLinearGen n hdim (fun i => X (φ i))
    (fun i => s (φ i)) (fun i => p (φ i)) U χ
    (fun i t ht => hrows.regular (φ i) ⟨by linarith [hT (φ i), ht.1], ht.2⟩)
    (fun i => (hrows.kernel_start (φ i)).trans (hT (φ i))) (fun i => hrows.pole_after (φ i))
    hreg hflat
  refine ⟨max C 0 * (1 + c), fun R => ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (hC (c * (1 + R.toNNReal))), hc R]
    with i hiC hic σ hσ x hx j
  have hxR : ‖x‖₊ ≤ R.toNNReal := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (mem_closedBall_zero_iff.mp hx).trans (le_max_left _ _)
  have hΛ : c * (1 + ‖x‖₊) ≤ c * (1 + R.toNNReal) := by gcongr
  have h := hiC _ hΛ j _ (hic σ hσ x hx)
  have hcx : ((c * (1 + ‖x‖₊) : ℝ≥0) : ℝ) = c * (1 + ‖x‖) := by
    rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnnorm]
  rw [hcx] at h
  have hlin : 1 + (c : ℝ) * (1 + ‖x‖) ≤ (1 + c) * (1 + ‖x‖) := by
    nlinarith [norm_nonneg x, c.coe_nonneg]
  calc |forwardChartCoordGen B y s p φ χ i j (σ, x)|
      ≤ C * (1 + c * (1 + ‖x‖)) := h
    _ ≤ max C 0 * (1 + c * (1 + ‖x‖)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * ((1 + c) * (1 + ‖x‖)) := mul_le_mul_of_nonneg_left hlin (le_max_right _ _)
    _ = max C 0 * (1 + c) * (1 + ‖x‖) := by ring

/-! ## The assemblies -/

/-- **C1 (Gen) over C1a, C1b, C1c.** The generic extraction `exists_subseq_heat_limit` (any
dimension, any finite index type) applied to the coordinates read in the charts as functions of
`(σ, x)`. Port of `centredForwardCoordinateLimit_of_children`. -/
theorem centredForwardCoordinateLimitGen_of_children {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)}
    (hJ : CentredForwardJointJetBoundsStatementGen.{u} E n Φ)
    (hgrowth : CentredForwardLinearGrowthStatementGen.{u} E n Φ)
    (hheat : CentredForwardHeatDefectStatementGen.{u} E n Φ) :
    CentredForwardCoordinateLimitStatementGen.{u} E n Φ := by
  intro hdim A X y s p B δ D hrows φ hφ U χ hreg hflat
  exact exists_subseq_heat_limit (fun j i => forwardChartCoordGen B y s p φ χ i j)
    (fun N j => hJ hdim A X y s p B δ D hrows φ hφ U χ hreg hflat N j)
    (hgrowth hdim A X y s p B δ D hrows φ hφ U χ hreg hflat)
    (hheat hdim A X y s p B δ D hrows φ hφ U χ hreg hflat)

/-- **`CentredForwardCoordinatesStatementGen` over C1 (Gen).** For each subsequence, C1 gives a
further subsequence and linear-growth heat solutions `F`; the hypothesis at `sᵢ - 1/16` forces
`F(-1/16) = ⟪u, ·⟫` (uniqueness of limits), `eq_inner_of_isLinearGrowthHeatSolution` (any `n`)
gives `F(0) = ⟪u, ·⟫`, and the slice `σ = 0` is the conclusion along that subsequence; the
subsequence principle concludes. Port of `centredForwardCoordinates_of_limit`. -/
theorem centredForwardCoordinatesGen_of_limit {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)}
    (hC1 : CentredForwardCoordinateLimitStatementGen.{u} E n Φ) :
    CentredForwardCoordinatesStatementGen.{u} E n Φ := by
  intro hdim _ _ A X y s p B δ D hrows φ hφ U χ u _ hreg hflat hpast
  refine LinearCoordinatesConvergeGen.of_forall_subseq fun ψ hψ => ?_
  obtain ⟨ψ', hψ', F, hF, hconv⟩ := hC1 hdim A X y s p B δ D hrows (fun i => φ (ψ i))
    (hφ.comp hψ) (fun i => U (ψ i)) (fun i => χ (ψ i)) (hreg.subseq hψ) (hflat.subseq hψ)
  refine ⟨ψ', hψ', ?_⟩
  have hpast' := (hpast.subseq hψ).subseq hψ'
  have ht : ∀ t : ℝ, t + -1 / 16 = t - 1 / 16 := fun t => by ring
  have hinit : ∀ j x, F j (-1 / 16) x = inner ℝ (u j) x := by
    intro j x
    refine eq_of_forall_dist_le fun ε hε => ?_
    have hA := hpast' {x} isCompact_singleton 0 (ε / 2) (half_pos hε)
    have hB := hconv (-1 / 16) ⟨le_rfl, by norm_num⟩ {x} isCompact_singleton 0 (ε / 2)
      (half_pos hε)
    obtain ⟨i, hiA, hiB⟩ := (hA.and hB).exists
    have a1 := hiA x rfl j
    have b1 := hiB x rfl j
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, forwardChartCoordGen,
      centredCoordsGen, ht] at a1 b1
    rw [abs_le] at a1 b1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [a1.1, a1.2, b1.1, b1.2]
  have hzero : ∀ j x, F j 0 x = inner ℝ (u j) x := fun j x =>
    eq_inner_of_isLinearGrowthHeatSolution (hF j) (u j) (hinit j) 0 ⟨by norm_num, le_rfl⟩ x
  intro K hK m ε hε
  filter_upwards [hconv 0 ⟨by norm_num, le_rfl⟩ K hK m ε hε] with i hi x hx j
  simpa only [forwardChartCoordGen, centredCoordsGen, add_zero, hzero] using hi x hx j

/-- **`CentredForwardCoordinatesStatementGen` (child C of J35) over the two open children**
C1a (joint jet bounds) and C1c (heat defect); C1b is proved. -/
theorem centredForwardCoordinatesGen_of_children {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)}
    (hJ : CentredForwardJointJetBoundsStatementGen.{u} E n Φ)
    (hheat : CentredForwardHeatDefectStatementGen.{u} E n Φ) :
    CentredForwardCoordinatesStatementGen.{u} E n Φ :=
  centredForwardCoordinatesGen_of_limit
    (centredForwardCoordinateLimitGen_of_children hJ (centredForwardLinearGrowthGen n Φ) hheat)

/-- The same closure with C1c supplied in its `n = 4` form, over C1a. -/
theorem centredForwardCoordinatesGen_of_jetBounds {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)}
    (hJ : CentredForwardJointJetBoundsStatementGen.{u} E n Φ)
    (hheat : CentredForwardJointJetBoundsStatementGen.{u} E n Φ →
      CentredForwardHeatDefectStatementGen.{u} E n Φ) :
    CentredForwardCoordinatesStatementGen.{u} E n Φ :=
  centredForwardCoordinatesGen_of_children hJ (hheat hJ)

end RicciFlow.Bamler.Structure
