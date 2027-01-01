/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenChartsProof
import RicciFlow.Bamler.MetricFlow.SliceMetric

/-! # The dimension-`n` regular core over the slice manifold `ℛ_{-a}`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cor_RRstar_RR` (l.5264) and
l.4552–4561.

`rowSliceRegularCoreStatementGen'_of_children` proves `RowSliceRegularCoreStatementGen'` (in
`RowSliceGenChartsProof.lean`) over two named children. It is the dimension-`n` port of the
`n = 4` argument `rowSliceRegularCore_of_children` (`RowSliceRegularCoreProof.lean`, not
imported here), with the slice-manifold helpers copied under new names.

**Proved here (the slice manifold part).** The limit is the slice manifold
`SliceManifold R.flow (-a) n` with its charted, smooth, Hausdorff and σ-compact structure, the
slice metric, and `toLimit` its inclusion `sliceInclusionGen` into the space-time (an
embedding, at time `-a`).

**The children.**

* `RowSliceRegularConvergenceStatementGen'` (the convergence part, Theorem 9.31): along a
  further subsequence, the potential and the charts into the rows with the metric, potential,
  test and point convergence, on this fixed limit, metric and inclusion.
* `RowSliceRegularSliceDimStatementGen'` (the regular slice is `n`-dimensional): every regular
  point of `R` at time `-a` lies in the image of `SliceManifold R.flow (-a) n`.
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

/-! ## The slice manifold of the limit (generic helpers) -/

/-- The inclusion of the slice manifold `SliceManifold F t n` into the space-time of `F`. -/
def sliceInclusionGen {I : Set ℝ} (F : MetricFlow.{u} I) (t : ℝ) (n : ℕ) :
    MetricFlow.SliceManifold F t n → F.SpaceTime :=
  fun z => ((z : F.regularPart) : F.SpaceTime)

/-- The inclusion of the slice manifold is a topological embedding. -/
theorem isEmbedding_sliceInclusionGen {I : Set ℝ} (F : MetricFlow.{u} I) (t : ℝ) (n : ℕ) :
    Topology.IsEmbedding (sliceInclusionGen F t n) :=
  Topology.IsEmbedding.subtypeVal.comp MetricFlow.SliceManifold.isEmbedding_val

/-- The slice manifold of a limit pair over `Iic 0` is σ-compact. -/
theorem sliceManifold_sigmaCompactSpace_gen {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hR : R.times = Iic 0) (t : ℝ) (n : ℕ) :
    SigmaCompactSpace (MetricFlow.SliceManifold R.flow t n) := by
  refine MetricFlow.SliceManifold.sigmaCompactSpace ?_ ?_
  · rw [hR]
    exact ordConnected_Iic
  · rw [hR]
    exact ⟨-1, by norm_num, 0, mem_Iic.2 le_rfl, by norm_num⟩

/-! ## The convergence part -/

/-- **Convergence of the rows on the regular slice manifold, dimension `n`.** The fields of
`RowSliceRegularCoreGen n` that are not intrinsic to `R`, for the fixed limit
`SliceManifold R.flow (-a) n` with its slice metric and its inclusion into the space-time.
The dimension-`n` sibling of `RowSliceRegularConvergence`. A statement shape, not a
hypothesis. -/
structure RowSliceRegularConvergenceGen (n : ℕ) [NeZero (Module.finrank ℝ E)]
    (X : ℕ → ClosedUnitRicciSource.{u} E)
    (h : ∀ i, (X i).HasRegularKernelSlab) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ)))
    (t : ℕ → ℝ) (a : ℝ) [SigmaCompactSpace (MetricFlow.SliceManifold R.flow (-a) n)] where
  /-- The further subsequence. -/
  κ : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono κ
  /-- The limit potential `f∞` on the slice. -/
  potential : MetricFlow.SliceManifold R.flow (-a) n → ℝ
  /-- The limit potential is smooth. -/
  potential_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ potential
  /-- The open chart domains. -/
  domain : ℕ → Set (MetricFlow.SliceManifold R.flow (-a) n)
  /-- The chart domains are open. -/
  domain_open : ∀ i, IsOpen (domain i)
  /-- The chart domains exhaust the slice. -/
  exhausts : ∀ K : Set (MetricFlow.SliceManifold R.flow (-a) n), IsCompact K →
    ∀ᶠ i in atTop, K ⊆ domain i
  /-- The spatial charts into the rows. -/
  chart : ∀ i, MetricFlow.SliceManifold R.flow (-a) n → (X (φ (κ i))).data.M
  /-- The charts are smooth on their domains. -/
  chart_smooth : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i)
  /-- On its domain each chart is a measurable embedding. -/
  chart_embedding : ∀ i,
    letI : MeasurableSpace (MetricFlow.SliceManifold R.flow (-a) n) := borel _
    MeasurableEmbedding ((domain i).domRestrict (chart i))
  /-- Parabolic smooth convergence to the slice metric. -/
  metric_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n))
      (MetricFlow.SliceManifold R.flow (-a) n),
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowMetricCoord (X (φ (κ i))).data.S.base.metric
          (t (φ (κ i))) (chart i) c)
        (limitMetricCoord (MetricFlow.SliceManifold.metric R.flow (-a) n) c)
  /-- Smooth convergence of the potentials on the slice. -/
  potential_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n))
      (MetricFlow.SliceManifold R.flow (-a) n),
    MapCInfConvergenceOnCompacts c.target
      (fun i z => kernelPotential (X (φ (κ i))).data.S.base.metric
        (X (φ (κ i))).kernel (t (φ (κ i))) (X (φ (κ i))).time
        (X (φ (κ i))).data.basepoint (chart i (c.symm z)))
      (fun z => potential (c.symm z))
  /-- Compact-test convergence of the actual row conjugate measures on the slice. -/
  tests : ∀ h : CompactlySupportedContinuousMap (MetricFlow.SliceManifold R.flow (-a) n) ℝ,
    0 ≤ h → (∀ x, h x ≤ 1) →
    letI : MeasurableSpace (MetricFlow.SliceManifold R.flow (-a) n) := borel _
    Tendsto (fun i => ∫ x, h x ∂(Measure.map Subtype.val
      ((conjugateKernelMeasure (X (φ (κ i))).data.S.base.metric
        (X (φ (κ i))).kernel (X (φ (κ i))).time
        (X (φ (κ i))).data.basepoint (t (φ (κ i)))).comap
          ((domain i).domRestrict (chart i))))) atTop
      (𝓝 (∫ x, h x ∂((riemannianVolumeMeasure (𝓡 n) (MetricFlow.SliceManifold R.flow (-a) n)
        (MetricFlow.SliceManifold.metric R.flow (-a) n)).withDensity
        fun x => ENNReal.ofReal (heatNormalizationGen n a * Real.exp (-potential x)))))
  /-- The chart images of `z` converge within `C` to the point `z` of the limit. -/
  chart_tendsto : ∀ z, RowPointsConvergeWithin C κ (fun i => t (φ (κ i)))
    (fun i => chart i z) (sliceInclusionGen R.flow (-a) n z)

/-- **Child (convergence on the regular slice manifold, Bamler II Theorem 9.31), dimension
`n`.** In the setting of `RowSliceRegularCoreStatementGen'`, there is a
`RowSliceRegularConvergenceGen n` on the slice manifold `SliceManifold R.flow (-a) n` with its
slice metric.

Source: Bamler II, `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (l.5430) and Bamler
III, `RF-30-arxiv-2.tex`, `Cor_RRstar_RR` (l.5264), l.4552–4561. Why it is true: as for the
`n = 4` sibling `RowSliceRegularConvergenceStatement` (`RowSliceRegularCoreProof.lean`).
Theorem 9.31 along a subsequence gives an exhaustion `U_i` of `ℛ` (paper sense, Theorem 9.31
on `ℛ* = ℛ`) by open sets and time-preserving diffeomorphisms `ψ_i` onto open subsets of the
rows with `ψ_i^* g_i → g^∞`, `ψ_i^* ∂_t → ∂_t` and the kernel densities converging in
`C^∞_loc`, and `ψ_i(x) → x` within `C`. The domains are the slices `(U_i)_{-a}`, the charts
the slices of `ψ_i` at `-a` read at `t_i`; the rows are almost static, so the metrics on the
window `t_i + [-η, η]` converge to the slice metric; the potential is `f∞` with
`v^∞ = (4πa)^{-n/2} e^{-f∞}` on `ℛ_{-a}` (Bamler III, l.4561). Nothing uses `n = 4`. -/
def RowSliceRegularConvergenceStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), ∀ hR : R.times = Iic 0,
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
    letI : SigmaCompactSpace (MetricFlow.SliceManifold R.flow (-a) n) :=
      sliceManifold_sigmaCompactSpace_gen hR (-a) n
    Nonempty (RowSliceRegularConvergenceGen n X hrows.hasRegularKernelSlab φ R C t a)

/-! ## The dimension part -/

/-- **Child (the regular slice `ℛ_{-a}` is `n`-dimensional).** In the setting of
`RowSliceRegularCoreStatementGen'`, every regular point `p` of `R` at time `-a` is a point of
the slice manifold `SliceManifold R.flow (-a) n`, i.e. some regular chart of `R` through `p`,
with `-a` in its open times, has dimension `n`.

Source: Bamler II, `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (l.5430) and Bamler
III, `RF-30-arxiv-2.tex`, `Cor_RRstar_RR` (l.5264). Why it is true: as in the `n = 4`
sibling `SplitStaticRows.mem_range_sliceManifoldInclusion` (`RowSliceRegularCoreProof.lean`):
transport the split static rows to limit rows on the window `Ioo (-a - 1) 0`; there `p` is a
point of `ℛ*` (Theorem 9.31 on `ℛ* = ℛ`, in the paper's sense), and every regular chart
through a point of `ℛ*` has dimension `dim E = n` (`limitRowStarDim`, already proved for
every `n`). -/
def RowSliceRegularSliceDimStatementGen' (E : Type uE) [NormedAddCommGroup E]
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
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 →
  ∀ p ∈ R.flow.regularPart, (p.time : ℝ) = -a → p ∈ range (sliceInclusionGen R.flow (-a) n)

/-! ## The parent -/

/-- **The dimension-`n` regular core over its two children**: `Limit` is the slice manifold
`SliceManifold R.flow (-a) n` with its slice metric and inclusion, `regular_mem` is the
dimension child, and the remaining fields are the convergence child. -/
theorem rowSliceRegularCoreStatementGen'_of_children {n k Δ : ℕ}
    (hconvC : RowSliceRegularConvergenceStatementGen'.{u} E n k Δ)
    (hdimC : RowSliceRegularSliceDimStatementGen'.{u} E n k Δ) :
    RowSliceRegularCoreStatementGen'.{u} E n k Δ := by
  intro hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have _ : SigmaCompactSpace (MetricFlow.SliceManifold R.flow (-a) n) :=
    sliceManifold_sigmaCompactSpace_gen hR (-a) n
  obtain ⟨P⟩ := hconvC hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs
    hconv t hage a ha hA
  exact ⟨{
    κ := P.κ
    strictMono := P.strictMono
    Limit := MetricFlow.SliceManifold R.flow (-a) n
    topology := inferInstance
    charts := inferInstance
    smooth := inferInstance
    t2 := inferInstance
    sigmaCompact := inferInstance
    metric := MetricFlow.SliceManifold.metric R.flow (-a) n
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
    toLimit := sliceInclusionGen R.flow (-a) n
    toLimit_isEmbedding := isEmbedding_sliceInclusionGen R.flow (-a) n
    toLimit_time := fun z => MetricFlow.SliceManifold.time_val z
    chart_tendsto := P.chart_tendsto
    regular_mem := hdimC hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs
      hconv a ha }⟩

end RicciFlow.Bamler.Structure
