/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowSlicePresentation
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.NaturalTopology

/-! # The diagonal-charts child over a chart core and its covering

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, setting of Subsection 15.1
(l.4552–4561) and the first sentence of the proof of `Thm_limit_from_almost_cone`
(l.5742); Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorems 9.31 and 9.58.

`rowSliceDiagonalCharts_of_children` proves the frozen `RowSliceDiagonalChartsStatement`
from two named children, both about an actual `𝔽`-limit `(φ, R, C)` of the kernel-slab
pairs (the conclusion of `exists_kernelSlabPair_limit`, unpacked):

* `RowSliceChartCoreStatement` (**chart core**, Bamler II Theorem 9.31 on `ℛ*`): along a
  further subsequence `φ ∘ κ` there is a `RowSliceCore`, namely every field of
  `RowSlicePresentation` except the entropy and `covers`, together with the tie to the
  `𝔽`-limit: an embedding `toLimit` of the limit slice into the space-time of `R` at time
  `-a`, such that the chart images `(chart i z, t_i)` converge within `C` to `toLimit z`,
  and every within-`C` limit of row points with `r_Rm ≥ ρ` lies in the image.
* `RowSliceChartCoversStatement` (**covering**, Bamler II Theorem 9.58 and the Gaussian
  bounds): every such tied core has the uniform row-side covering `RowSliceCore.Covers`.

Proved here: the subsequence rows `SplitStaticRows.comp`, the reindexing of a
presentation `RowSlicePresentation.ofComp`, the assembly of a core and its covering into a
presentation `RowSliceCore.toPresentation`, and the parent.

**Why the `𝔽`-limit is taken afresh.** The parent's hypothesis `KernelSlabPairLimit X …`
lives along its own subsequence, unrelated to the given `ψ`; so the parent applies
`exists_kernelSlabPair_limit` to the rows `X ∘ ψ` (every subsequence again satisfies the
hypotheses). The given hypothesis is not needed.

**Why the covering needs the tie.** "Every presentation covers" is false: an empty
`Limit`, or a small open piece of `ℛ*_{-a}`, satisfies every other field. The field
`good_limits` of the core excludes both whenever the rows have points with `r_Rm ≥ ρ`
that converge within `C`: their limits must be in the image of `toLimit`.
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
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Subsequences of the rows and of presentations -/

/-- A subsequence of split static rows is split static. -/
theorem SplitStaticRows.comp {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (h : SplitStaticRows k A X δ y)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    SplitStaticRows k A (fun i => X (ψ i)) (fun i => δ (ψ i)) (fun i => y (ψ i)) where
  tolerance_pos i := h.tolerance_pos (ψ i)
  tolerance_tendsto := h.tolerance_tendsto.comp hψ.tendsto_atTop
  tolerance_le i := h.tolerance_le (ψ i)
  kernel_start i := h.kernel_start (ψ i)
  regular i := h.regular (ψ i)
  entropy i := h.entropy (ψ i)
  split i := h.split (ψ i)
  static i := h.static (ψ i)

/-- A presentation of the rows `X ∘ ψ` is a presentation of `X` along `ψ ∘ subsequence`. -/
def RowSlicePresentation.ofComp {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (P : RowSlicePresentation (fun i => X (ψ i)) (fun i => t (ψ i))) :
    RowSlicePresentation X t where
  subsequence i := ψ (P.subsequence i)
  strictMono := hψ.comp P.strictMono
  entropy := P.entropy
  entropy_converges := P.entropy_converges
  age := P.age
  age_pos := P.age_pos
  age_converges := P.age_converges
  Limit := P.Limit
  metric := P.metric
  potential := P.potential
  potential_smooth := P.potential_smooth
  domain := P.domain
  domain_open := P.domain_open
  exhausts := P.exhausts
  chart := P.chart
  chart_smooth := P.chart_smooth
  chart_embedding := P.chart_embedding
  metric_converges := P.metric_converges
  potential_converges := P.potential_converges
  tests := P.tests
  covers := P.covers

/-! ## Row points converging within the correspondence -/

/-- The family of the kernel-slab pairs of the rows `φ n` with the limit pair `R`. -/
abbrev rowSlabFamily [NeZero (Module.finrank ℝ E)] (X : ℕ → ClosedUnitRicciSource.{u} E)
    (h : ∀ i, (X i).HasRegularKernelSlab) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    ∀ o : Option ℕ, MetricFlowPair.{u} (o.elim (Iic (0 : ℝ))
      (fun n => Icc (X (φ n)).kernelStart (X (φ n)).time)) :=
  varyingFamily (I := fun n => Icc (X (φ n)).kernelStart (X (φ n)).time)
    (fun n => (X (φ n)).kernelSlabPair (h (φ n))) R

/-- **Row points converge within the correspondence** (Bamler II, Definition 6.18 for points,
in its kernel form `PointConvergesWithin`): the points `x n` of the rows `φ (κ n)`, at the row
times `s n`, read as space-time points of the kernel-slab pairs, converge within `C`
(reindexed along `κ`) to the point `p` of the limit pair. -/
def RowPointsConvergeWithin [NeZero (Module.finrank ℝ E)] {X : ℕ → ClosedUnitRicciSource.{u} E}
    {h : ∀ i, (X i).HasRegularKernelSlab} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ)))
    (κ : ℕ → ℕ) (s : ℕ → ℝ) (x : ∀ n, (X (φ (κ n))).data.M) (p : R.flow.SpaceTime) : Prop :=
  ∃ xs : ∀ n, ((X (φ (κ n))).kernelSlabPair (h (φ (κ n)))).flow.SpaceTime,
    (∀ n, ((xs n).time : ℝ) = s n ∧ Subtype.val (xs n).point = x n) ∧
    (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => rowSlabFamily X h φ R (o.map κ))
        p xs o).time)
      (fun o => (MetricFlow.SmoothConvergence.extend
        (P := fun o => rowSlabFamily X h φ R (o.map κ))
        p xs o).point) ∅


/-! ## The chart core tied to the `𝔽`-limit -/

/-- **The chart core of a presentation, tied to an `𝔽`-limit `(φ, R, C)`.** Along `φ ∘ κ`:
every field of `RowSlicePresentation` except the entropy and `covers`, with age `a`, and the
tie: an embedding `toLimit` of the limit slice into the space-time of `R` at time `-a`, such
that `(chart i z, t_i) → toLimit z` within `C`, and every within-`C` limit of row points
with curvature radius `≥ ρ` lies in its image (Bamler II, Theorems 9.31 and 9.58: the image
is the slice `ℛ*_{-a}`). A statement shape, not a hypothesis. -/
structure RowSliceCore [NeZero (Module.finrank ℝ E)] (X : ℕ → ClosedUnitRicciSource.{u} E)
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
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit]
  [smooth : IsManifold (𝓡 4) ∞ Limit]
  [t2 : T2Space Limit]
  [sigmaCompact : SigmaCompactSpace Limit]
  /-- The static limit metric. -/
  metric : SmoothRiemannianMetric (𝓡 4) Limit
  /-- The limit potential `f∞` on the slice. -/
  potential : Limit → ℝ
  /-- The limit potential is smooth. -/
  potential_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ potential
  /-- The open chart domains. -/
  domain : ℕ → Set Limit
  /-- The chart domains are open. -/
  domain_open : ∀ i, IsOpen (domain i)
  /-- The chart domains exhaust the limit. -/
  exhausts : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i
  /-- The spatial charts into the rows. -/
  chart : ∀ i, Limit → (X (φ (κ i))).data.M
  /-- The charts are smooth on their domains. -/
  chart_smooth : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i)
  /-- On its domain each chart is a measurable embedding. -/
  chart_embedding : ∀ i, letI : MeasurableSpace Limit := borel Limit
    MeasurableEmbedding ((domain i).domRestrict (chart i))
  /-- Parabolic smooth convergence to the static limit metric. -/
  metric_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit,
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowMetricCoord (X (φ (κ i))).data.S.base.metric
          (t (φ (κ i))) (chart i) c)
        (limitMetricCoord metric c)
  /-- Smooth convergence of the potentials on the slice. -/
  potential_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit,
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
      (𝓝 (∫ x, h x ∂((riemannianVolumeMeasure (𝓡 4) Limit metric).withDensity
        fun x => ENNReal.ofReal ((4 * Real.pi * a)⁻¹ ^ 2 * Real.exp (-potential x)))))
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

attribute [instance] RowSliceCore.topology RowSliceCore.charts RowSliceCore.smooth
  RowSliceCore.t2 RowSliceCore.sigmaCompact

/-- The uniform row-side covering of a chart core (the field `covers` of
`RowSlicePresentation`). -/
def RowSliceCore.Covers [NeZero (Module.finrank ℝ E)] {X : ℕ → ClosedUnitRicciSource.{u} E}
    {h : ∀ i, (X i).HasRegularKernelSlab} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ))} {t : ℕ → ℝ} {a : ℝ} (P : RowSliceCore X h φ R C t a) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ G : ℝ, ∃ K : Set P.Limit, IsCompact K ∧
    ∀ᶠ i in atTop, ∀ x : (X (φ (P.κ i))).data.M,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (P.κ i))).data.S x (t (φ (P.κ i))) →
      kernelPotential (X (φ (P.κ i))).data.S.base.metric (X (φ (P.κ i))).kernel
        (t (φ (P.κ i))) (X (φ (P.κ i))).time (X (φ (P.κ i))).data.basepoint x ≤ G →
      ∃ z ∈ K, z ∈ P.domain i ∧ P.chart i z = x

/-- A chart core with its covering, along rows whose entropies and ages converge, is a
presentation along `φ ∘ κ`. -/
def RowSliceCore.toPresentation [NeZero (Module.finrank ℝ E)]
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {h : ∀ i, (X i).HasRegularKernelSlab} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ))} {t : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (P : RowSliceCore X h φ R C t a)
    (hcov : P.Covers) {W : ℝ} (hW : Tendsto (fun i => (X i).entropy) atTop (𝓝 W))
    (hage : Tendsto (fun i => (X i).time - t i) atTop (𝓝 a)) :
    RowSlicePresentation X t where
  subsequence i := φ (P.κ i)
  strictMono := hφ.comp P.strictMono
  entropy := W
  entropy_converges := hW.comp (hφ.comp P.strictMono).tendsto_atTop
  age := a
  age_pos := ha
  age_converges := hage.comp (hφ.comp P.strictMono).tendsto_atTop
  Limit := P.Limit
  metric := P.metric
  potential := P.potential
  potential_smooth := P.potential_smooth
  domain := P.domain
  domain_open := P.domain_open
  exhausts := P.exhausts
  chart := P.chart
  chart_smooth := P.chart_smooth
  chart_embedding := P.chart_embedding
  metric_converges := P.metric_converges
  potential_converges := P.potential_converges
  tests := P.tests
  covers := hcov

/-! ## The two children and the parent -/

/-- **Child (chart core, Bamler II Theorem 9.31 on `ℛ*`, with Theorem 9.58).** For split
static rows with pole time `0` and an actual `𝔽`-limit `(φ, R, C)` of their kernel-slab pairs
(the conclusion of `exists_kernelSlabPair_limit`), and slices whose ages converge to
`a ∈ [1, 2]`, there is a chart core tied to `(φ, R, C)` along a further subsequence.

Source: Bamler III, `RF-30-arxiv-2.tex`, l.4552–4561 (the maps `ψ_i : U_i → V_i` of Bamler II
Theorem 9.31 on `R*`) and l.5742. Why it is true: `Limit` is the slice `ℛ*_{-a}`, a smooth
four-manifold (the rows are noncollapsed, `exists_regularChart_dim_eq_of_mem_smoothSet`), and
`toLimit` its inclusion. The charts are Bamler's `ψ_i` (`thm921_atlas_of_setting_isOpen`
on time windows, glued as in `LimitRowGlueLocalAtlas`), restricted to the slice after the
flow of `∂_t` from `-a` to `t_i`. Theorem 9.31 gives the metric (static, as `δ_i → 0`),
potential and test convergence, and `chart_tendsto` (Theorem 9.21(d)). `good_limits` is
Theorem 9.58 (`thm924`): a within-`C` limit of points with `r_Rm ≥ ρ` (unscathed
`P(x_i; ρ)`, `|Rm| ≤ ρ⁻²`, volume floor from noncollapsing) lies in `ℛ*`. -/
def RowSliceChartCoreStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = 4, WorkingAssumptionStatement.{u} E Δ →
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
    Nonempty (RowSliceCore X hrows.hasRegularKernelSlab φ R C t a)

/-- **Child (covering, Bamler II Theorem 9.58 and the Gaussian bounds).** In the situation of
the chart core, every chart core tied to `(φ, R, C)` has the uniform row-side covering.

Source: Bamler III, `RF-30-arxiv-2.tex`, l.5742 (the slice presentation used for the mass
of `{r_Rm ≥ ρ, f ≤ G}`). Why it is true: otherwise there are rows `i_j` and points `x_j` with
`r_Rm ≥ ρ`, `f ≤ G` and no preimage in a fixed compact `K`. By the Gaussian bounds and
`H`-concentration, `f ≤ G` bounds the distance to the `H`-centres, so a subsequence converges
within `C` to some `p`; by `good_limits`, `p = toLimit z∞`. The limits of such points form a
compact subset of `ℛ*_{-a}` (closed, bounded, and at distance `≥ ρ` from the singular set), so
`K` can be a compact neighbourhood of its preimage. Since also `chart z∞ → toLimit z∞`, the
two row sequences converge together in `g(t_i)` (Theorem 9.31 on `ℛ*`); the charts are
almost-isometric embeddings near `z∞` (`metric_converges`), so `x_j = chart z_j` with
`z_j → z∞`, eventually in `K ∩ domain`, a contradiction. -/
def RowSliceChartCoversStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = 4, WorkingAssumptionStatement.{u} E Δ →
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
    ∀ P : RowSliceCore X hrows.hasRegularKernelSlab φ R C t a, P.Covers

/-- **The diagonal-charts child over the chart core and the covering.** Along `ψ` the rows
`X ∘ ψ` are split static rows; their kernel-slab pairs have an `𝔽`-limit `(φ, R, C)`
(`exists_kernelSlabPair_limit`); the chart core along `φ ∘ κ` with its covering is a
presentation of `X ∘ ψ`, hence of `X` along `ψ ∘ φ ∘ κ`. -/
theorem rowSliceDiagonalCharts_of_children {k Δ : ℕ}
    (hcore : RowSliceChartCoreStatement.{u} E k Δ)
    (hcov : RowSliceChartCoversStatement.{u} E k Δ) :
    RowSliceDiagonalChartsStatement.{u} E k Δ := by
  intro hdim hWA A X δ y hrows htime hself _ t hage ψ hψ W a ha hW hA
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hrows' := hrows.comp hψ
  have htime' : ∀ i, (X (ψ i)).time = 0 := fun i => htime (ψ i)
  obtain ⟨φ, hφ, R, hR, hfc, hRb, hR0, C, hCc, hCs, hconv⟩ :=
    hrows'.kernelSlabPairLimit htime'
  obtain ⟨P⟩ := hcore hdim hWA A _ _ _ hrows' htime' (fun i => hself (ψ i)) φ hφ R hR hfc hRb
    hR0 C hCc hCs hconv (fun i => t (ψ i)) (fun i => hage (ψ i)) a ha hA
  have hP := hcov hdim hWA A _ _ _ hrows' htime' (fun i => hself (ψ i)) φ hφ R hR hfc hRb
    hR0 C hCc hCs hconv (fun i => t (ψ i)) (fun i => hage (ψ i)) a ha hA P
  exact ⟨RowSlicePresentation.ofComp hψ (P.toPresentation hφ (one_pos.trans_le ha.1) hP hW hA),
    fun i => φ (P.κ i), hφ.comp P.strictMono, rfl⟩

end RicciFlow.Bamler.Structure
