/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenCharts
import RicciFlow.Bamler.Structure.RowSliceChartCoreProof

/-! # The dimension-`n` chart core and local charts over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, setting of Subsection 15.1
(l.4545–4561) and the proof of `Thm_limit_from_almost_cone` (l.5742–5856); Bamler II,
arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, l.5430) and
`Thm_conv_parab_nbhd` (Theorem 9.58, l.6202).

* `rowSliceChartCoreStatementGen'_of_children` proves `RowSliceChartCoreStatementGen'` from
  the dimension-`n` siblings of the two children of `rowSliceChartCore_of_children`
  (`RowSliceChartCoreProof.lean`): good limits are regular (Theorem 9.58) and a regular
  core covering `ℛ_{-a}` exists (Theorem 9.31 on `ℛ* = ℛ`).
* `rowSliceCoreLocalChartsStatementGen'_of_children` proves
  `RowSliceCoreLocalChartsStatementGen'` from two children: the charts of a core eventually
  cover a fixed row ball about the chart image of `z` inside the image of a neighbourhood `N`,
  with a curvature-radius floor there (`RowSliceCoreChartBallsStatementGen'`), and two
  sequences of row points with a curvature-radius floor converging within `C` to the same
  point have row distance tending to `0` (`RowSliceGoodPointsCloseStatementGen'`).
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

/-! ## The regular core in dimension `n` -/

/-- **A dimension-`n` chart core covering the regular slice.** Every field of
`RowSliceCoreGen n` except `good_limits`; instead, the image of `toLimit` contains the regular
slice `ℛ_{-a}` of `R` (Bamler II Theorem 9.31 on `ℛ* = ℛ`, Bamler III `Cor_RRstar_RR`). The
dimension-`n` sibling of `RowSliceRegularCore`. A statement shape, not a hypothesis. -/
structure RowSliceRegularCoreGen (n : ℕ) [NeZero (Module.finrank ℝ E)]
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
  /-- The image of `toLimit` contains the regular slice `ℛ_{-a}` of `R`. -/
  regular_mem : ∀ p ∈ R.flow.regularPart, (p.time : ℝ) = -a → p ∈ range toLimit

attribute [instance] RowSliceRegularCoreGen.topology RowSliceRegularCoreGen.charts
  RowSliceRegularCoreGen.smooth RowSliceRegularCoreGen.t2 RowSliceRegularCoreGen.sigmaCompact

/-- **A dimension-`n` regular core is a chart core** once the within-`C` limits of row points
with `r_Rm ≥ ρ`, along every further subsequence, are regular points at time `-a`. -/
def RowSliceRegularCoreGen.toCore {n : ℕ} [NeZero (Module.finrank ℝ E)]
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {h : ∀ i, (X i).HasRegularKernelSlab} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ))} {t : ℕ → ℝ} {a : ℝ} (P : RowSliceRegularCoreGen n X h φ R C t a)
    (hgood : ∀ ρ : ℝ, 0 < ρ → ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ (x : ∀ i, (X (φ (P.κ (σ i)))).data.M) (p : R.flow.SpaceTime),
        (∀ i, ENNReal.ofReal ρ ≤
          curvatureRadius (X (φ (P.κ (σ i)))).data.S (x i) (t (φ (P.κ (σ i))))) →
        RowPointsConvergeWithin C (fun i => P.κ (σ i)) (fun i => t (φ (P.κ (σ i)))) x p →
        p ∈ R.flow.regularPart ∧ (p.time : ℝ) = -a) :
    RowSliceCoreGen n X h φ R C t a where
  κ := P.κ
  strictMono := P.strictMono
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
  toLimit := P.toLimit
  toLimit_isEmbedding := P.toLimit_isEmbedding
  toLimit_time := P.toLimit_time
  chart_tendsto := P.chart_tendsto
  good_limits ρ hρ σ hσ x p hx hp :=
    have hreg := hgood ρ hρ σ hσ x p hx hp
    P.regular_mem p hreg.1 hreg.2

/-! ## The two children of the chart core -/

/-- **Child (good limits are regular, Bamler II Theorem 9.58), dimension `n`.** The sibling of
`RowSliceGoodLimitRegularStatement` with `Module.finrank ℝ E = n`, `0 < n`: along every
subsequence `κ`, a within-`C` limit `p` of row points with curvature radius `≥ ρ > 0` at the
times `t (φ (κ i))` is a regular point of the limit flow `R`.

Source: Bamler II, `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` (l.6202): an unscathed
`P°(x_i; ρ, -ρ², ρ²)` with `|Rm| ≤ ρ⁻²` and a volume floor `|B(x_i, ρ)| ≥ c ρⁿ` (Bamler I
noncollapsing from the row entropy floor) puts the limit in `ℛ* ⊆ ℛ`. Nothing in the
argument uses `n = 4`. -/
def RowSliceGoodLimitRegularStatementGen' (E : Type uE) [NormedAddCommGroup E]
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
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ ρ : ℝ, 0 < ρ →
  ∀ (x : ∀ i, (X (φ (κ i))).data.M) (p : R.flow.SpaceTime),
    (∀ i, ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (κ i))).data.S (x i) (t (φ (κ i)))) →
    RowPointsConvergeWithin C κ (fun i => t (φ (κ i))) x p →
    p ∈ R.flow.regularPart

/-- **Child (slice convergence on the regular slice, Bamler II Theorem 9.31 on `ℛ* = ℛ`),
dimension `n`.** The sibling of `RowSliceRegularCoreStatement`: along a further subsequence
there is a `RowSliceRegularCoreGen n`, a smooth `n`-manifold embedded by `toLimit` into the
time `-a` slice of `R` with image containing `ℛ_{-a}`, with charts into the rows.

Source: Bamler II, `Thm_smooth_convergence` (l.5430) and Bamler III, `Cor_RRstar_RR`
(l.5264), l.4552–4561. The regular part of the limit of `n`-dimensional rows is a smooth
`n`-dimensional Ricci flow spacetime; the density of `ν^∞` is `(4πa)^{-n/2} e^{-f}`
(Bamler III, l.4561, `dν = (4πτ)^{-n/2} e^{-f} dg`). -/
def RowSliceRegularCoreStatementGen' (E : Type uE) [NormedAddCommGroup E]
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
    Nonempty (RowSliceRegularCoreGen n X hrows.hasRegularKernelSlab φ R C t a)

/-- **The dimension-`n` chart core over its two children.** The regular core along `κ`; for a
further subsequence `σ`, a good limit along `κ ∘ σ` is regular (child, along `κ ∘ σ`) and has
time `-a` (`t_i → -a`), so it lies in the image. -/
theorem rowSliceChartCoreStatementGen'_of_children {n k Δ : ℕ}
    (hreg : RowSliceGoodLimitRegularStatementGen'.{u} E n k Δ)
    (hcore : RowSliceRegularCoreStatementGen'.{u} E n k Δ) :
    RowSliceChartCoreStatementGen'.{u} E n k Δ := by
  intro hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨P⟩ := hcore hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs
    hconv t hage a ha hA
  refine ⟨P.toCore fun ρ hρ σ hσ x p hx hp => ⟨?_, ?_⟩⟩
  · exact hreg hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t
      hage a ha hA (fun i => P.κ (σ i)) (P.strictMono.comp hσ) ρ hρ x p hx hp
  · have hmono : StrictMono fun i => φ (P.κ (σ i)) := hφ.comp (P.strictMono.comp hσ)
    have ht : Tendsto (fun i => t (φ (P.κ (σ i)))) atTop (𝓝 (-a)) := by
      have h1 := hA.comp hmono.tendsto_atTop
      have h2 : (fun i => t (φ (P.κ (σ i)))) =
          fun i => -(((fun i => (X i).time - t i) ∘ fun i => φ (P.κ (σ i))) i) := by
        funext i
        simp [htime]
      rw [h2]
      exact h1.neg
    exact tendsto_nhds_unique hp.tendsto_time ht

/-! ## The local charts -/

/-- **Child (the charts of a core cover a fixed row ball), dimension `n`.** In the setting of
`RowSliceCoreLocalChartsStatementGen'`, for every chart core `P`, every `z` and every
neighbourhood `N` of `z` there are radii `r, ρ' > 0` such that, for large `i`, the chart image
`P.chart i z` has curvature radius `≥ ρ'` at the time `t (φ (P.κ i))`, and every row point
within row distance `r` of it at that time is the chart image of a point of `N` in the
domain.

Source: Bamler III, `RF-30-arxiv-2.tex`, l.4552–4561 (the `ψ_i` are diffeomorphisms onto
open sets with `ψ_i^* g^i → g` in `C^∞_loc`). Why it is true for every core `P`: choose a
chart `c` at `z` and a compact `g^∞`-ball `B̄(z, r₀) ⊆ N ∩ c.source`; by `exhausts` it lies in
`P.domain i` for large `i`, and by `metric_converges` (`p = 2`, time window `η`) the pulled
back metrics are `(1 ± ε)`-close to `g^∞` with bounded curvature on it. So `P.chart i` is an
injective (`chart_embedding`) local diffeomorphism there, and a row curve of length `< r₀/2`
from `P.chart i z` lifts until it would leave `B(z, r₀)`, which costs length `≥ r₀/(1+ε)`;
hence the row ball of radius `r := r₀/2` is covered. The same estimates at times
`t + τ`, `|τ| ≤ η`, bound `|Rm|` on a parabolic ball, giving `ρ'`. -/
def RowSliceCoreChartBallsStatementGen' (E : Type uE) [NormedAddCommGroup E]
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
  ∀ z : P.Limit, ∀ N ∈ 𝓝 z, ∃ r : ℝ, 0 < r ∧ ∃ ρ' : ℝ, 0 < ρ' ∧ ∀ᶠ i in atTop,
    ENNReal.ofReal ρ' ≤
      curvatureRadius (X (φ (P.κ i))).data.S (P.chart i z) (t (φ (P.κ i))) ∧
    ∀ q : (X (φ (P.κ i))).data.M,
      riemannianEDistOf ((X (φ (P.κ i))).data.S.base.metric (t (φ (P.κ i))))
        (P.chart i z) q < ENNReal.ofReal r →
      ∃ w ∈ N, w ∈ P.domain i ∧ P.chart i w = q

/-- **Child (good row points with a common limit are close), dimension `n`.** In the row
setting, let `x'` be row points along `κ` and `x` row points along a further subsequence
`κ ∘ σ`, at the slices `t (φ ·)`, with curvature radius `≥ ρ > 0` (eventually, for `x'`), both
converging within `C` to the same point `p` of `R`. Then their row distance at the slice
tends to `0`.

Source: Bamler II, `synthflow31-arxiv-2.tex`, Definition 6.10 (convergence of points is
convergence of their backward kernels) and `Thm_conv_parab_nbhd` (l.6202). Why it is true:
along the common index `κ (σ i)` the two backward kernels converge within `C` to `ν_p`, so
their `W₁`-distance at almost every time `s < -a` of a compact interval tends to `0`. At
`s = t_i - θ`, `θ ≪ ρ²`, the curvature bound `|Rm| ≤ ρ⁻²` on `P(x_i; ρ)` and `P(x'_i; ρ)`
places an `H_n`-centre of each kernel within `C √θ` of its base point, with the metrics at
times `s` and `t_i` uniformly comparable there; so `d_{t_i}(x'_i, x_i) ≤ C √θ + o(1)`, and
`θ → 0`. -/
def RowSliceGoodPointsCloseStatementGen' (E : Type uE) [NormedAddCommGroup E]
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
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ σ : ℕ → ℕ, StrictMono σ → ∀ ρ : ℝ, 0 < ρ →
  ∀ (x' : ∀ i, (X (φ (κ i))).data.M) (x : ∀ i, (X (φ (κ (σ i)))).data.M)
    (p : R.flow.SpaceTime),
    (∀ᶠ i in atTop, ENNReal.ofReal ρ ≤
      curvatureRadius (X (φ (κ i))).data.S (x' i) (t (φ (κ i)))) →
    (∀ i, ENNReal.ofReal ρ ≤
      curvatureRadius (X (φ (κ (σ i)))).data.S (x i) (t (φ (κ (σ i))))) →
    RowPointsConvergeWithin C κ (fun i => t (φ (κ i))) x' p →
    RowPointsConvergeWithin C (fun i => κ (σ i)) (fun i => t (φ (κ (σ i)))) x p →
    ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop,
      riemannianEDistOf ((X (φ (κ (σ i)))).data.S.base.metric (t (φ (κ (σ i)))))
        (x' (σ i)) (x i) < ENNReal.ofReal r

/-- **The dimension-`n` local charts over their two children.** For `N ∈ 𝓝 z` the chart
images eventually cover a row ball of radius `r` about `P.chart i z` inside `P.chart i '' N`
(child), and the good points `x i` are eventually within `r` of `P.chart (σ i) z`, since both
converge within `C` to `P.toLimit z` (child, with `x' := P.chart · z`, `chart_tendsto`). -/
theorem rowSliceCoreLocalChartsStatementGen'_of_children {n k Δ : ℕ}
    (hcov : RowSliceCoreChartBallsStatementGen'.{u} E n k Δ)
    (hnear : RowSliceGoodPointsCloseStatementGen'.{u} E n k Δ) :
    RowSliceCoreLocalChartsStatementGen'.{u} E n k Δ := by
  intro hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA P ρ hρ z N hN σ hσ x hx hp
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨r, hr, ρ', hρ', hball⟩ := hcov hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc
    hRb hR0 C hCc hCs hconv t hage a ha hA P z N hN
  have hclose := hnear hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs
    hconv t hage a ha hA P.κ P.strictMono σ hσ (min ρ ρ') (lt_min hρ hρ')
    (fun i => P.chart i z) x (P.toLimit z)
    (hball.mono fun i hi => (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hi.1)
    (fun i => (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hx i))
    (P.chart_tendsto z) hp r hr
  filter_upwards [hσ.tendsto_atTop.eventually hball, hclose] with i hi hci
  exact hi.2 (x i) hci

end RicciFlow.Bamler.Structure
