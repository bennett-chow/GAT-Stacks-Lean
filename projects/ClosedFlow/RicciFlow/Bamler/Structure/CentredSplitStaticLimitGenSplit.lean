/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitGenClosure

/-! # hLim-Gen child 1 (stages 1–2) over named children (top-down split)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7101–7144. Target: `CentredSplitStaticLimitStatementGen E n`
(`CentredSplitStaticEntropyLimitGenClosure.lean`), the centred static `(n - 2)`-split limit with
complete fiber.

The split follows the proved dimension-four assembly (`centredSplitStaticLimit_of_children`,
`centredSplitStaticLimit_of_shifted_children`, `centredSplitStaticPastFiberLimit''_of_core`),
whose Gen rows already exist in the `HLimGen*.lean` files:

* the entropy part of the limit comes from the blow-down child
  `CentredBlowDownEntropyStatementGen` (child 2 of the parent, already reduced to the blow-down
  charts and `hDevWA`), exactly as at `n = 4`;
* the geometric part is `CentredSplitStaticFiberLimitStatementGen` (child F below), the limit
  structure `CentredSplitStaticFiberLimitGen` without the entropy fields.

Child F is further split (`centredSplitStaticLimitGen_of_coreChildren`) into

* `CentredFlatCoreStatementGen` (core, lines 7101–7150): the past rows converge to flat `ℝⁿ`
  by charts, with linear limit coordinates; also the input of the blow-down charts (2a);
* `CentredForwardCompactnessStatementGen` (row 21, lines 7141–7150): forward `C^q` convergence;
* `CentredSplitStaticFiberLimitAssemblyStatementGen`: the port of the proved `n = 4` assembly
  from the core, the flat model `FlatModelGen` (row 19, proved: `flatModelGenStatement`), the
  interior Shi bounds (row 22, proved: `centredForwardInteriorShiGen`) and forward compactness.

Proved here: `CentredSplitStaticFiberLimitGen.withEntropy`, `centredSplitStaticLimitGen_of_children`
and `centredSplitStaticLimitGen_of_coreChildren`.

**Edge cases.** At `n = 2` (`k = 0`) the coordinates are `Fin 0 → ℝ`, `splitFiber` is the whole
slice, `local_split` is a plain chart and the fiber component is the component of the limit; the
statement says that closed rows (e.g. flat tori of diameter `→ ∞`) with the floor on intrinsic
`Dᵢ`-balls, `Dᵢ → ∞`, have a complete Ricci-flat (so flat) pointed limit, which is true. At
`n = 3` (`k = 1`) the fiber is a level surface of one coordinate and the limit splits off `ℝ`;
the source argument applies verbatim. Nothing in the bundle forces `n ≥ 4`, and every child
below is stated for all `n ≥ 2` with the same edge-case reading.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The geometric limit without the entropy fields -/

/-- **The centred static split fiber limit in dimension `n`**: `CentredSplitStaticLimitGen`
without the entropy fields (`entropyScale`, `entropy_converges`). The dimension-four form is
`CentredSplitStaticFiberLimit` (`CentredSplitStaticLimitProof.lean`). -/
structure CentredSplitStaticFiberLimitGen (n k : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (p : ∀ i, (X i).data.M) (s : ℕ → ℝ) where
  /-- The selected subsequence. -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- The regular part of the limit near the centres. -/
  Limit : Type u
  [topology : TopologicalSpace Limit]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
  [smooth : IsManifold (𝓡 n) ∞ Limit]
  [t2 : T2Space Limit]
  [sigmaCompact : SigmaCompactSpace Limit]
  /-- The static limit metric. -/
  metric : SmoothRiemannianMetric (𝓡 n) Limit
  /-- The limit splitting coordinates. -/
  coordinate : Fin k → Limit → ℝ
  /-- The limit coordinates are smooth. -/
  coordinate_smooth : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coordinate a)
  /-- The limit of the centres. -/
  basepoint : Limit
  /-- The open chart domains. -/
  domain : ℕ → Set Limit
  /-- The chart domains are open. -/
  domain_open : ∀ i, IsOpen (domain i)
  /-- The chart domains exhaust the limit. -/
  exhausts : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i
  /-- The spatial charts into the rows. -/
  chart : ∀ i, Limit → (X (subsequence i)).data.M
  /-- The charts are smooth on their domains. -/
  chart_smooth : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i)
  /-- Lifts of the centres. -/
  lift : ℕ → Limit
  /-- The lifts are chart preimages of the centres on late rows. -/
  lift_spec : ∀ᶠ i in atTop, lift i ∈ domain i ∧ chart i (lift i) = p (subsequence i)
  /-- The lifts converge to the basepoint. -/
  lift_tendsto : Tendsto lift atTop (𝓝 basepoint)
  /-- Parabolic smooth convergence around the centre times, uniformly in time. -/
  metric_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit,
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X (subsequence i)).data.S.base.metric
          (s (subsequence i)) (chart i) c)
        (limitMetricCoord metric c)
  /-- Smooth convergence of the splitting coordinates at the centre times. -/
  coordinate_converges : ∀ a : Fin k, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit,
    MapCInfConvergenceOnCompacts c.target
      (fun i z => y (subsequence i) a (s (subsequence i)) (chart i (c.symm z)))
      (fun z => coordinate a (c.symm z))
  /-- The static limit is Ricci flat. -/
  ricci_flat : ∀ x : Limit, metricRicciAt metric x = 0
  /-- Local isometric splitting off `ℝ^k` along the limit coordinates. -/
  local_split : ∀ x : Limit, ∃ V : Set (EuclideanSpace ℝ (Fin (n - k)) ×
      EuclideanSpace ℝ (Fin k)), IsOpen V ∧
    ∃ ψ : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k) → Limit,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n) ∞
        ψ V ∧ InjOn ψ V ∧ IsOpen (ψ '' V) ∧ x ∈ ψ '' V ∧
      (∀ z ∈ V, Function.Injective (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n) ψ z)) ∧
      (∀ z ∈ V, ∀ a, coordinate a (ψ z) = z.2 a) ∧
      (∀ z ∈ V, ∀ v w : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k),
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, v.2))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (v.1, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, w.2)) = 0) ∧
      (∀ z ∈ V, ∀ z' ∈ V, z.1 = z'.1 →
        ∀ v w : EuclideanSpace ℝ (Fin (n - k)),
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (w, 0)) =
          metric.inner (ψ z')
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z' (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z' (w, 0)))
  /-- Completeness of the fiber component through the basepoint. -/
  fiber_complete : ∀ x : ℕ → Limit,
    (∀ j, x j ∈ connectedComponentIn
      {z | ∀ a, coordinate a z = coordinate a basepoint} basepoint) →
    (∀ η : ℝ, 0 < η → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      riemannianEDistOf metric (x i) (x j) < ENNReal.ofReal η) →
    ∃ xlim ∈ connectedComponentIn
      {z | ∀ a, coordinate a z = coordinate a basepoint} basepoint,
      Tendsto x atTop (𝓝 xlim)
  /-- The curvature floor `r_Rm ≥ 1/2` along the fiber component. -/
  fiber_curvature : ∀ x ∈ connectedComponentIn
      {z | ∀ a, coordinate a z = coordinate a basepoint} basepoint,
    ∀ z, riemannianEDistOf metric x z < ENNReal.ofReal (1 / 2) →
      Real.sqrt (normSq0S metric z 4 (metricRm04At metric z)) ≤ 4

/-- A fiber limit with full-sequence convergence of the centred entropies at every scale
`Λ ≥ 1` is a `CentredSplitStaticLimitGen`, with entropy limits `ℓ`. -/
def CentredSplitStaticFiberLimitGen.withEntropy {n k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {p : ∀ i, (X i).data.M} {s : ℕ → ℝ} (F : CentredSplitStaticFiberLimitGen n k X y p s)
    (ℓ : ℝ → ℝ)
    (hℓ : ∀ Λ : ℝ, 1 ≤ Λ → Tendsto (fun i => pointedNashEntropy (X i).data.S.base.metric
      (X i).kernel (s i - Λ ^ 2) (s i) (p i)) atTop (𝓝 (ℓ Λ))) :
    CentredSplitStaticLimitGen n k X y p s :=
  letI := F.topology
  letI := F.charts
  haveI := F.smooth
  haveI := F.t2
  haveI := F.sigmaCompact
  { subsequence := F.subsequence
    strictMono := F.strictMono
    entropyScale := ℓ
    entropy_converges := fun Λ hΛ => (hℓ Λ hΛ).comp F.strictMono.tendsto_atTop
    Limit := F.Limit
    metric := F.metric
    coordinate := F.coordinate
    coordinate_smooth := F.coordinate_smooth
    basepoint := F.basepoint
    domain := F.domain
    domain_open := F.domain_open
    exhausts := F.exhausts
    chart := F.chart
    chart_smooth := F.chart_smooth
    lift := F.lift
    lift_spec := F.lift_spec
    lift_tendsto := F.lift_tendsto
    metric_converges := F.metric_converges
    coordinate_converges := F.coordinate_converges
    ricci_flat := F.ricci_flat
    local_split := F.local_split
    fiber_complete := F.fiber_complete
    fiber_curvature := F.fiber_curvature }

/-! ## The children -/

/-- **Child F (stages 1–2, geometric part): the centred static split fiber limit, dimension
`n`.** Bamler III, proof of `Lem_improve_rrm_10`, lines 7101–7144. Rows satisfying the bundle
`CentredSplitRowsGen n (fiberFloorGen (n - 2))` have a subsequence converging, on the regular
part near the centres, to a static Ricci-flat limit that splits off `ℝ^{n-2}` along the limit
of the normalized coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))`, whose fiber component through the
basepoint is complete with `|Rm| ≤ 4` near it.

*Why true (source).* `𝔽`-compactness and the Claim (lines 7104–7121, from `r_Rm(pᵢ, sᵢ) ≥ 1`)
give `(pᵢ, sᵢ) → x∞ ∈ ℛ`; `Lem_splitting_map_HE_control_beyond` and `Lem_conv_P_star` give
`yᵢ → y∞` smoothly on `ℛ` (lines 7122–7125); `Thm_limit_from_strong_splitting`,
`Prop_eps_reg_codim_2` and `Thm_limit_from_static` at `Δ ≤ 2` give the splitting
`ℛ' × ℝ^{n-2}` and `Ric ≡ 0` (lines 7126–7132); the implicit-function lift of `Σ∞` points into
`Σᵢ` and the intrinsic floor (v), `Dᵢ → ∞`, give the complete fiber with `r_Rm ≥ 1/2`
(lines 7134–7144). This is `CentredSplitStaticFiberLimitStatement` with `ℝ⁴` replaced by `ℝⁿ`.

*Route.* `centredSplitStaticLimitGen_of_coreChildren`: over the flat core, forward compactness
and the assembly port. -/
def CentredSplitStaticFiberLimitStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    Nonempty (CentredSplitStaticFiberLimitGen n (n - 2) X
      (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i)))
      p s)

/-- **Child Core (lines 7101–7150): the rows converge to flat `ℝⁿ`, dimension `n`.** Along a
subsequence there are centred charts `ψᵢ : ℝⁿ → Mᵢ` such that the time-`sᵢ` and time-`(sᵢ - τ)`
slices converge to `ℝⁿ` (`EuclideanChartsConverge`), the normalized coordinates converge to the
last `n - 2` coordinate projections (`SplitCoordinatesConverge`), and the pulled-back metrics
converge to the Euclidean one jointly on a past window `[sᵢ - η, sᵢ]`. The dimension-four form
is `CentredFlatCoreStatement` (`CentredFlatCoreProof.lean`).

*Why true (source).* The component of `ℛ_{(-3/2,-1)}` through `x∞` is a constant flow on
`ℝⁿ/Γ`: the complete flat fiber (lines 7134–7144) times `ℝ^{n-2}` (lines 7126–7132); `Γ` is
trivial by non-collapsing (`HKThmNLC`), and the flow is constant flat `ℝⁿ` on `(-3/2, 0)` by
pseudolocality (lines 7145–7150). The convergence is smooth on `ℛ`, so it gives the charts at
both slices and on the past window, with linear, orthonormal limit coordinates vanishing at
`x∞`; a rotation of the charts makes them the last `n - 2` projections.

*Route and reuse.* Port of `centredFlatCore_of_children` (plan row 18): forward flat charts
(row 5, proved: `forwardFlatChartsGen`), past flat charts (row 17, over A1 = the flat past limit
and row 16 linear coordinates), forward coordinates (row 17), splitting `L²` decay (row 15, over
rows 6–10: local geometry `centredFlatWindowLocalGeometryGen`, `P*` bounds, kernel floor
`centredChartKernelFloorGen`, jet comparison `centredChartJetComparisonGen'`). The same core
gives the blow-down charts (grandchild 2a) by the port of `centredBlowDownCharts_of_core`. Size:
rows 15–18 ≈ 3k lines by the plan plus A1; must be split again (A1 first). -/
def CentredFlatCoreStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
      EuclideanChartsConverge (fun i => X (φ i)) n (fun i => s (φ i)) (fun i => p (φ i)) U ψ ∧
      (∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ EuclideanChartsConverge (fun i => X (φ i)) n
        (fun i => s (φ i) - τ) (fun i => p (φ i)) U ψ) ∧
      SplitCoordinatesConverge (fun i => X (φ i)) n (fun i => s (φ i)) ψ
        (fun i => splittingLinearAction (B (φ i))
          (poleShiftedCoordinates (y (φ i)) (s (φ i)) (p (φ i)))) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
        MapCPConvergenceOn
          (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
          (fun i => rowMetricCoord (X (φ i)).data.S.base.metric (s (φ i)) (ψ i)
            (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))))
          (fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin n) => inner ℝ q.2.2.1 q.2.2.2)

/-- **Child AA (row 21, lines 7141–7150): forward compactness, dimension `n`.** Past `C^q`
convergence of the pulled-back metrics on `[sᵢ - η, sᵢ]`, pseudolocality bounds
`|Rm| ≤ a/t + b` for every `a, b > 0` on `(sᵢ, sᵢ + 1]` and uniform forward derivative bounds
(interior Shi) give forward `C^q` convergence on `[sᵢ, sᵢ + η]` to the same static limit. The
dimension-four form is `CentredForwardCompactnessStatement`
(`CentredForwardExtensionShiftedProof.lean`, open at `n = 4` as well).

*Why true.* The bounds give equicontinuity of every derivative on a forward window, and
Arzelà–Ascoli with a diagonal argument gives a `C^q`-convergent subsequence for every `q`; its
limit `h∞` solves the coordinate Ricci flow equation with `h∞(0)` the limit metric; the
pseudolocality bounds for all `a, b` give `Rm(h∞(σ)) = 0` for `σ > 0`, so `h∞` is static, and
uniqueness of the limit gives convergence of the whole sequence. Only the chart dimension `n`
changes from `n = 4`. Size ≈ 400–600 lines (Arzelà–Ascoli in coordinates). -/
def CentredForwardCompactnessStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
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
  (∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set Limit, IsCompact K →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (s i + t)) (chart i x) ≤
        a / t + b) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ θ : ℝ, 0 < θ ∧ ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ v ∈ Icc 0 θ ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
        ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) v‖ ≤
          C) →
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc 0 η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)

/-- **Child Asm (assembly port): the fiber limit from the flat core and forward compactness,
dimension `n`.** Bamler III, lines 7126–7150 read on the flat model. A row family with the
flat core (charts to `ℝⁿ`, linear coordinates, past window) and forward compactness has the
centred static split fiber limit, built on the flat model `ℝ^{n-2} × ℝ^{2}` itself.

*Why true.* This is the port of the proved `n = 4` assembly
`centredSplitStaticPastFiberLimit''_of_core` (limit `Limit := ℝⁿ` from `FlatModelGen`, row 19,
proved: `flatModelGenStatement`; `ricci_flat`, `local_split` and the complete flat fiber are
model facts: `flatMetricGen_ricci`, `flatSplitGen`, `flat_fiber_complete_gen`; `|Rm| = 0`),
then `centredForwardStaticExtension''_of_children` (interior Shi, row 22, proved:
`centredForwardInteriorShiGen`; shifted pseudolocality from the slice at `s - τ`; forward
compactness, child AA) and `centredSplitStaticFiberLimit_of_children''` (gluing the past and
forward windows). Every step is proved at `n = 4`; the port replaces `Fin 4`, `𝓡 4` and
`Fin 2` by `Fin n`, `𝓡 n` and `Fin (n - 2)` (the `local_split` field needs the cast
`Fin (n - (n - 2)) ≃ Fin 2`, already handled in `HLimGenFlatModelProof.lean`). It is an
implication between two non-trivial statements, not a restatement of child F: it carries no
geometry of the rows beyond the core's conclusion. Size ≈ 500–700 lines (port). -/
def CentredSplitStaticFiberLimitAssemblyStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  CentredFlatCoreStatementGen.{u} E n → CentredForwardCompactnessStatementGen.{u} E n →
    CentredSplitStaticFiberLimitStatementGen.{u} E n

/-! ## The closures -/

/-- **hLim-Gen child 1 over the fiber limit and the blow-down** (`Lem_improve_rrm_10`, lines
7101–7161): the blow-down child gives full-sequence convergence of the centred entropies to `0`
at every scale `Λ ≥ 1` (`centredEntropy_tendsto_zero_of_blowDownGen`), so the fiber limit
carries the entropy fields with `entropyScale ≡ 0`. The port of
`centredSplitStaticLimit_of_children`. -/
theorem centredSplitStaticLimitGen_of_children {n : ℕ}
    (hFib : CentredSplitStaticFiberLimitStatementGen.{u} E n)
    (hBlow : CentredBlowDownEntropyStatementGen.{u} E n) :
    CentredSplitStaticLimitStatementGen.{u} E n := by
  intro hdim hn hW A X y s p B δ D hrows
  obtain ⟨F⟩ := hFib hdim hn hW A X y s p B δ D hrows
  obtain ⟨ρ, hρ, hρδ, hN⟩ := hBlow hdim hn hW A X y s p B δ D hrows
  exact ⟨F.withEntropy (fun _ => 0) fun Λ hΛ =>
    centredEntropy_tendsto_zero_of_blowDownGen (by omega) X p s δ hrows.tol_pos
      hrows.regular hrows.kernel_start hrows.pole_after ρ hρ hρδ hN Λ hΛ⟩

/-- **hLim-Gen child 1 over the core children**: the flat core, forward compactness (row 21),
the assembly port and the blow-down child. -/
theorem centredSplitStaticLimitGen_of_coreChildren {n : ℕ}
    (hAsm : CentredSplitStaticFiberLimitAssemblyStatementGen.{u} E n)
    (hCore : CentredFlatCoreStatementGen.{u} E n)
    (hAA : CentredForwardCompactnessStatementGen.{u} E n)
    (hBlow : CentredBlowDownEntropyStatementGen.{u} E n) :
    CentredSplitStaticLimitStatementGen.{u} E n :=
  centredSplitStaticLimitGen_of_children (hAsm hCore hAA) hBlow

/-- **hLim-Gen over the stage children of the split**: the core children of child 1, the
blow-down charts (grandchild 2a) and the flat development `hDevWA`. -/
theorem centredSplitStaticEntropyLimitGen_of_coreChildren {n : ℕ}
    (hAsm : CentredSplitStaticFiberLimitAssemblyStatementGen.{u} E n)
    (hCore : CentredFlatCoreStatementGen.{u} E n)
    (hAA : CentredForwardCompactnessStatementGen.{u} E n)
    (hCharts : CentredBlowDownChartsStatementGen.{u} E n)
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{u} E) :
    CentredSplitStaticEntropyLimitStatementGen.{u} E n :=
  centredSplitStaticEntropyLimitGen_of_stageChildren
    (centredSplitStaticLimitGen_of_coreChildren hAsm hCore hAA
      (centredBlowDownEntropyGen_of_children (lemWeakBckwdsPseudoWA_of_dev hDevWA) hCharts))
    hCharts hDevWA

end RicciFlow.Bamler.Structure
