/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowSliceGoodPoints
import RicciFlow.Bamler.Structure.ConeLimitEngineConeGen

/-! # Dimension-`n` siblings of the row-slice chart statements (drafts)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, setting of Subsection 15.1
(l.4552–4561) and the proof of `Thm_limit_from_almost_cone` (l.5742–5856); Bamler II,
arXiv v2 `synthflow31-arxiv-2.tex`, Theorems 6.20, 9.31 and 9.58.

The chart core `RowSliceCore` of `ConeLimitRowSliceDiagonalCharts` is four-dimensional: the
limit slice is modelled on `𝓡 4` and its Gaussian density is `(4πa)^{-2} e^{-f}`.
`RowSliceCoreGen n` is the same structure with model `𝓡 n` and density
`(4πa)^{-n/2} e^{-f}` (`heatNormalizationGen n a`), field by field; `RowSliceCoreGen.toFour`
and `RowSliceCore.toGen` convert at `n = 4`.

The statements `RowSliceChartCoreStatement`, `RowSliceCoreLocalChartsStatement` and
`RowSlicePointKernelLimitStatement` take `Module.finrank ℝ E = 4`; here `= n`, with `0 < n`
(it gives the instance `NeZero (Module.finrank ℝ E)` the statements need). No other
dimension constant enters them: the `H`-concentration constant is already
`bamlerHn (Module.finrank ℝ E)`.

Each `…Gen'` statement is a **draft (Lane A); Lane C reviews and freezes**; the bridges
`…Gen'_four` identify the instance `n = 4` with the frozen statement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open RicciFlow.Bamler.Variance
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The chart core in dimension `n` -/

/-- **Draft (Lane A); C reviews and freezes.** The chart core of `RowSliceCore` with the
limit slice an `n`-manifold (model `𝓡 n`) and Gaussian density `(4πa)^{-n/2} e^{-f}`
(Bamler III, `RF-30-arxiv-2.tex`, l.4552–4561: `dν = (4πτ)^{-n/2} e^{-f} dg`); every other
field is that of `RowSliceCore`. A statement shape, not a hypothesis. -/
structure RowSliceCoreGen (n : ℕ) [NeZero (Module.finrank ℝ E)]
    (X : ℕ → ClosedUnitRicciSource.{u} E)
    (h : ∀ i, (X i).HasRegularKernelSlab) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ)))
    (t : ℕ → ℝ) (a : ℝ) where
  /-- The further subsequence. -/
  κ : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono κ
  /-- The regular part of the limit slice. -/
  Limit : Type u
  [topology : TopologicalSpace Limit]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
  [smooth : IsManifold (𝓡 n) ∞ Limit]
  [t2 : T2Space Limit]
  [sigmaCompact : SigmaCompactSpace Limit]
  /-- The static limit metric. -/
  metric : SmoothRiemannianMetric (𝓡 n) Limit
  /-- The limit potential `f∞` on the slice. -/
  potential : Limit → ℝ
  /-- The limit potential is smooth. -/
  potential_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ potential
  /-- The open chart domains. -/
  domain : ℕ → Set Limit
  /-- The chart domains are open. -/
  domain_open : ∀ i, IsOpen (domain i)
  /-- The chart domains exhaust the limit. -/
  exhausts : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i
  /-- The spatial charts into the rows. -/
  chart : ∀ i, Limit → (X (φ (κ i))).data.M
  /-- The charts are smooth on their domains. -/
  chart_smooth : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i)
  /-- On its domain each chart is a measurable embedding. -/
  chart_embedding : ∀ i, letI : MeasurableSpace Limit := borel Limit
    MeasurableEmbedding ((domain i).domRestrict (chart i))
  /-- Parabolic smooth convergence to the static limit metric. -/
  metric_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit,
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowMetricCoord (X (φ (κ i))).data.S.base.metric
          (t (φ (κ i))) (chart i) c)
        (limitMetricCoord metric c)
  /-- Smooth convergence of the potentials on the slice. -/
  potential_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit,
    MapCInfConvergenceOnCompacts c.target
      (fun i z => kernelPotential (X (φ (κ i))).data.S.base.metric
        (X (φ (κ i))).kernel (t (φ (κ i))) (X (φ (κ i))).time
        (X (φ (κ i))).data.basepoint (chart i (c.symm z)))
      (fun z => potential (c.symm z))
  /-- Compact-test convergence of the actual row conjugate measures on the slice. -/
  tests : ∀ h : CompactlySupportedContinuousMap Limit ℝ, 0 ≤ h → (∀ x, h x ≤ 1) →
    letI : MeasurableSpace Limit := borel Limit
    Tendsto (fun i => ∫ x, h x ∂(Measure.map Subtype.val
      ((conjugateKernelMeasure (X (φ (κ i))).data.S.base.metric
        (X (φ (κ i))).kernel (X (φ (κ i))).time
        (X (φ (κ i))).data.basepoint (t (φ (κ i)))).comap
          ((domain i).domRestrict (chart i))))) atTop
      (𝓝 (∫ x, h x ∂((riemannianVolumeMeasure (𝓡 n) Limit metric).withDensity
        fun x => ENNReal.ofReal (heatNormalizationGen n a * Real.exp (-potential x)))))
  /-- The tie: the limit slice inside the space-time of the limit pair. -/
  toLimit : Limit → R.flow.SpaceTime
  /-- `toLimit` is a topological embedding (natural topology of the space-time). -/
  toLimit_isEmbedding : Topology.IsEmbedding toLimit
  /-- `toLimit` lands in the time `-a` slice. -/
  toLimit_time : ∀ z, ((toLimit z).time : ℝ) = -a
  /-- The chart images of `z` converge within `C` to `toLimit z`. -/
  chart_tendsto : ∀ z, RowPointsConvergeWithin C κ (fun i => t (φ (κ i))) (fun i => chart i z)
    (toLimit z)
  /-- Within-`C` limits of row points with curvature radius `≥ ρ` lie in the image. -/
  good_limits : ∀ ρ : ℝ, 0 < ρ → ∀ σ : ℕ → ℕ, StrictMono σ →
    ∀ (x : ∀ i, (X (φ (κ (σ i)))).data.M) (p : R.flow.SpaceTime),
      (∀ i, ENNReal.ofReal ρ ≤
        curvatureRadius (X (φ (κ (σ i)))).data.S (x i) (t (φ (κ (σ i))))) →
      RowPointsConvergeWithin C (fun i => κ (σ i)) (fun i => t (φ (κ (σ i)))) x p →
      p ∈ range toLimit

attribute [instance] RowSliceCoreGen.topology RowSliceCoreGen.charts RowSliceCoreGen.smooth
  RowSliceCoreGen.t2 RowSliceCoreGen.sigmaCompact

section Four
variable [NeZero (Module.finrank ℝ E)] {X : ℕ → ClosedUnitRicciSource.{u} E}
  {h : ∀ i, (X i).HasRegularKernelSlab} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
    (Iic (0 : ℝ))} {t : ℕ → ℝ} {a : ℝ}

/-- A four-dimensional chart core of `RowSliceCoreGen` is a `RowSliceCore`. -/
def RowSliceCoreGen.toFour (P : RowSliceCoreGen 4 X h φ R C t a) :
    RowSliceCore X h φ R C t a where
  __ := P
  tests f h0 h1 := by simpa only [heatNormalizationGen_four] using P.tests f h0 h1

/-- A `RowSliceCore` is a four-dimensional `RowSliceCoreGen`. -/
def RowSliceCore.toGen (P : RowSliceCore X h φ R C t a) :
    RowSliceCoreGen 4 X h φ R C t a where
  __ := P
  tests f h0 h1 := by simpa only [heatNormalizationGen_four] using P.tests f h0 h1

end Four

/-! ## The three statements in dimension `n` -/

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceChartCoreStatement`: for split static rows with pole time `0` and an `𝔽`-limit
`(φ, R, C)` of their kernel-slab pairs, and slice ages converging to `a ∈ [1, 2]`, there is a
chart core in dimension `n` (`ℛ*_{-a}`, an `n`-manifold) tied to `(φ, R, C)`. -/
def RowSliceChartCoreStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 →
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 → Tendsto (fun i => (X i).time - t i) atTop (𝓝 a) →
    Nonempty (RowSliceCoreGen n X hrows.hasRegularKernelSlab φ R C t a)

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSliceCoreLocalChartsStatement`: for every chart core in dimension `n` tied to
`(φ, R, C)`, row points with curvature radius `≥ ρ` converging within `C` to `toLimit z` are
eventually chart images of points of any neighbourhood of `z`. -/
def RowSliceCoreLocalChartsStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 →
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 → Tendsto (fun i => (X i).time - t i) atTop (𝓝 a) →
  ∀ P : RowSliceCoreGen n X hrows.hasRegularKernelSlab φ R C t a,
  ∀ ρ : ℝ, 0 < ρ → ∀ z : P.Limit, ∀ N ∈ 𝓝 z, ∀ σ : ℕ → ℕ, StrictMono σ →
  ∀ x : ∀ i, (X (φ (P.κ (σ i)))).data.M,
    (∀ i, ENNReal.ofReal ρ ≤
      curvatureRadius (X (φ (P.κ (σ i)))).data.S (x i) (t (φ (P.κ (σ i))))) →
    RowPointsConvergeWithin C (fun i => P.κ (σ i)) (fun i => t (φ (P.κ (σ i)))) x
      (P.toLimit z) →
    ∀ᶠ i in atTop, ∃ w ∈ N, w ∈ P.domain (σ i) ∧ P.chart (σ i) w = x i

/-- **Draft (Lane A); C reviews and freezes.** Dimension-`n` sibling of
`RowSlicePointKernelLimitStatement`: in the row setting, a conjugate heat flow `μ` of `R` on
the open past of `-a` with variance `≤ Hₙ (-a - s)`, which is the within-`C` limit of the
backward kernels of good row points, is the backward kernel of a point of `R_{-a}`. -/
def RowSlicePointKernelLimitStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 →
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 → Tendsto (fun i => (X i).time - t i) atTop (𝓝 a) →
  ∀ σ : ℕ → ℕ, StrictMono σ → ∀ ρ : ℝ, 0 < ρ → ∀ G : ℝ,
  ∀ xs : ∀ n, ((X (φ (σ n))).kernelSlabPair
      (hrows.hasRegularKernelSlab (φ (σ n)))).flow.SpaceTime,
    (∀ n, ((xs n).time : ℝ) = t (φ (σ n))) →
    (∀ n, ENNReal.ofReal ρ ≤
      curvatureRadius (X (φ (σ n))).data.S (xs n).point.val (t (φ (σ n)))) →
    (∀ n, kernelPotential (X (φ (σ n))).data.S.base.metric (X (φ (σ n))).kernel
      (t (φ (σ n))) (X (φ (σ n))).time (X (φ (σ n))).data.basepoint (xs n).point.val ≤ G) →
  ∀ (ha' : -a ∈ R.times)
    (μ : (R.flow.restrict (inter_subset_left :
      R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
    (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
      ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (-a - s))) →
    MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts (C.reindex (Option.map σ))
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R (o.map σ)).times ∩
        Iio (o.elim (-a) fun n => ((xs n).time : ℝ)))
      (fun _ => inter_subset_left)
      (fun o => match o with
        | none => μ
        | some n => MetricFlow.kernelFlowFrom _ (xs n).time (xs n).point inter_subset_left
            fun _ hs => hs.2.le) ∅ →
    ∃ p : R.flow.Slice ⟨-a, ha'⟩,
      μ = MetricFlow.kernelFlowFrom R.flow ⟨-a, ha'⟩ p inter_subset_left fun _ hs => hs.2.le

/-! ## Bridges at `n = 4` -/

theorem rowSliceChartCoreStatementGen'_four {k Δ : ℕ} :
    RowSliceChartCoreStatementGen'.{u} E 4 k Δ ↔ RowSliceChartCoreStatement.{u} E k Δ := by
  constructor
  · intro h hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage
      a ha hA
    let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    obtain ⟨P⟩ := h hdim (by norm_num) hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
      hCc hCs hconv t hage a ha hA
    exact ⟨P.toFour⟩
  · intro h hdim _ hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage
      a ha hA
    let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    obtain ⟨P⟩ := h hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
      hCc hCs hconv t hage a ha hA
    exact ⟨P.toGen⟩

theorem rowSliceCoreLocalChartsStatementGen'_four {k Δ : ℕ} :
    RowSliceCoreLocalChartsStatementGen'.{u} E 4 k Δ ↔
      RowSliceCoreLocalChartsStatement.{u} E k Δ := by
  constructor
  · intro h hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage
      a ha hA P
    let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    exact h hdim (by norm_num) hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
      hCc hCs hconv t hage a ha hA P.toGen
  · intro h hdim _ hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage
      a ha hA P
    let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    exact h hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
      hCc hCs hconv t hage a ha hA P.toFour

theorem rowSlicePointKernelLimitStatementGen'_four {k Δ : ℕ} :
    RowSlicePointKernelLimitStatementGen'.{u} E 4 k Δ ↔
      RowSlicePointKernelLimitStatement.{u} E k Δ :=
  ⟨fun h hdim => h hdim (by norm_num), fun h hdim _ => h hdim⟩

end RicciFlow.Bamler.Structure
