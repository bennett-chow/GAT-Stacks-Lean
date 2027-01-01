/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceChartCoreProof
import RicciFlow.Bamler.Structure.LimitRowStarDim
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.ConeLimitRowLimitRowAdapterLimit
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting
import RicciFlow.Bamler.MetricFlow.SliceMetric

/-! # The regular core over the slice manifold `ℛ_{-a}`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cor_RRstar_RR` (l.5264,
`ℛ* = ℛ`).

`rowSliceRegularCore_of_children` proves the frozen `RowSliceRegularCoreStatement E k Δ`,
generically in `(k, Δ)`, over one named child `RowSliceRegularConvergenceStatement E k Δ`.

**Proved here (the slice manifold part).** The limit is the slice manifold
`Limit := SliceManifold R.flow (-a) 4` of the regular part (journal Theorem 9.12(a)), with its
charted, smooth, Hausdorff and σ-compact structure (`SliceManifold.sigmaCompactSpace`), the
slice metric `SliceManifold.metric R.flow (-a) 4`, and `toLimit` its inclusion into the
space-time (an embedding, at time `-a`). The field `regular_mem` is proved: every regular point
`p` of `R` at time `-a` lies in a regular chart `c` with `-a` relatively interior to its times;
transporting the split static rows to limit rows
(`SplitStaticRows.isLimitRowSlabLimit`, `SplitStaticRows.limitRow_tolerance_tendsto`), on the
window `Ioo (-a - 1) 0` the point `p` is in `ℛ*` (`limitRowRegularStar`, `ℛ ⊆ ℛ*`), and so
`c.dim = dim E = 4` (`limitRowStarDim`); hence `p` is a point of the slice manifold.

**The child (the convergence part).** `RowSliceRegularConvergence`: the further subsequence,
the potential and the charts into the rows with the metric, potential, test and point
convergence, on this fixed `Limit`, metric and `toLimit`.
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

/-! ## The slice manifold of the limit -/

/-- The inclusion of the slice manifold `SliceManifold F t n` into the space-time of `F`. -/
def sliceManifoldInclusion {I : Set ℝ} (F : MetricFlow.{u} I) (t : ℝ) (n : ℕ) :
    MetricFlow.SliceManifold F t n → F.SpaceTime :=
  fun z => ((z : F.regularPart) : F.SpaceTime)

/-- The inclusion of the slice manifold is a topological embedding. -/
theorem isEmbedding_sliceManifoldInclusion {I : Set ℝ} (F : MetricFlow.{u} I) (t : ℝ)
    (n : ℕ) : Topology.IsEmbedding (sliceManifoldInclusion F t n) :=
  Topology.IsEmbedding.subtypeVal.comp MetricFlow.SliceManifold.isEmbedding_val

/-- The slice manifold of a limit pair over `Iic 0` is σ-compact. -/
theorem sliceManifold_sigmaCompactSpace {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hR : R.times = Iic 0) (t : ℝ) (n : ℕ) :
    SigmaCompactSpace (MetricFlow.SliceManifold R.flow t n) := by
  refine MetricFlow.SliceManifold.sigmaCompactSpace ?_ ?_
  · rw [hR]
    exact ordConnected_Iic
  · rw [hR]
    exact ⟨-1, by norm_num, 0, mem_Iic.2 le_rfl, by norm_num⟩

/-- **The regular slice `ℛ_{-a}` is four-dimensional.** For split static rows with pole time
`0` and an `𝔽`-limit `(φ, R, C)` of their kernel-slab pairs, every regular point `p` of `R`
at a time `-a < 0` is a point of the slice manifold `SliceManifold R.flow (-a) 4`, when
`dim E = 4`: on the window `Ioo (-a - 1) 0`, `p ∈ ℛ*` (`limitRowRegularStar`) and every chart
of `R` through a point of `ℛ*` has dimension `dim E` (`limitRowStarDim`). -/
theorem SplitStaticRows.mem_range_sliceManifoldInclusion [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = 4) {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))} (hR : R.times = Iic 0)
    (hfut : R.flow.IsFutureContinuous)
    (hbounds : ∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1)
    (hsing : R.HasSingletonSlice 0)
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ))}
    (hcomplete : ∀ t, CompleteSpace (C.Space t))
    (hsep : ∀ t, TopologicalSpace.SeparableSpace (C.Space t))
    (hconv : ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅)
    {a : ℝ} (ha : 0 < a) (p : R.flow.SpaceTime) (hp : p ∈ R.flow.regularPart)
    (hpa : (p.time : ℝ) = -a) :
    p ∈ range (sliceManifoldInclusion R.flow (-a) 4) := by
  have hZ := hrows.isLimitRowSlabLimit htime hφ hR hfut hbounds hsing hcomplete hsep hconv
  have hlim := hrows.limitRow_tolerance_tendsto htime
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ (-a - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hsw : (p.time : ℝ) ∈ Ioo (-a - 1) 0 := by
    rw [hpa]
    constructor <;> linarith
  have hstar : p ∈ limitRowStar hrows.limitRow φ R (hrows.rowSlabCorrespondenceToLimitRow htime C)
      N (-a - 1) hI hIn hcompat :=
    ⟨hsw, limitRowRegularStar E A hrows.limitRow hlim φ R _ hZ (-a - 1) N hS hI hIn hcompat
      (limitRowWindowPoint_mem_regularPart _ φ R hR N (-a - 1) p.time.2 hsw p.point hp)⟩
  obtain ⟨c, hc, q, hq⟩ := hp
  have hcq : c.toSpaceTime q ∈ limitRowStar hrows.limitRow φ R
      (hrows.rowSlabCorrespondenceToLimitRow htime C) N (-a - 1) hI hIn hcompat := by
    rw [hq]
    exact hstar
  have hdimc : c.dim = 4 :=
    (limitRowStarDim A hrows.limitRow hlim φ R _ hZ (-a - 1) N hlt hS hI hIn hcompat c q
      hcq).trans hdim
  obtain ⟨b, s⟩ := q
  have hs : (s : ℝ) = -a := by
    rw [← hpa, ← hq]
    rfl
  have hmem : -a ∈ c.openTimes := ⟨hs ▸ s.2, by rw [← hpa]; exact hc⟩
  refine MetricFlow.SliceManifold.mem_range_coe_iff.2 ⟨c, ⟨hmem, hdimc⟩, b, ?_⟩
  refine Eq.trans ?_ hq
  exact congrArg (fun s' => c.toSpaceTime (b, s')) (Subtype.ext hs.symm)

/-! ## The child: convergence on the slice manifold -/

/-- **Convergence of the rows on the regular slice manifold.** The fields of
`RowSliceRegularCore` that are not intrinsic to `R`, for the fixed limit
`SliceManifold R.flow (-a) 4` with its slice metric and its inclusion into the space-time: a
further subsequence `κ`, the limit potential, the open chart domains exhausting the slice and
the charts into the rows, with the metric, potential and test convergence and the convergence
of chart images within `C`. A statement shape, not a hypothesis. -/
structure RowSliceRegularConvergence [NeZero (Module.finrank ℝ E)]
    (X : ℕ → ClosedUnitRicciSource.{u} E)
    (h : ∀ i, (X i).HasRegularKernelSlab) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ)))
    (t : ℕ → ℝ) (a : ℝ) [SigmaCompactSpace (MetricFlow.SliceManifold R.flow (-a) 4)] where
  /-- The further subsequence. -/
  κ : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono κ
  /-- The limit potential `f∞` on the slice. -/
  potential : MetricFlow.SliceManifold R.flow (-a) 4 → ℝ
  /-- The limit potential is smooth. -/
  potential_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ potential
  /-- The open chart domains. -/
  domain : ℕ → Set (MetricFlow.SliceManifold R.flow (-a) 4)
  /-- The chart domains are open. -/
  domain_open : ∀ i, IsOpen (domain i)
  /-- The chart domains exhaust the slice. -/
  exhausts : ∀ K : Set (MetricFlow.SliceManifold R.flow (-a) 4), IsCompact K →
    ∀ᶠ i in atTop, K ⊆ domain i
  /-- The spatial charts into the rows. -/
  chart : ∀ i, MetricFlow.SliceManifold R.flow (-a) 4 → (X (φ (κ i))).data.M
  /-- The charts are smooth on their domains. -/
  chart_smooth : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i)
  /-- On its domain each chart is a measurable embedding. -/
  chart_embedding : ∀ i,
    letI : MeasurableSpace (MetricFlow.SliceManifold R.flow (-a) 4) := borel _
    MeasurableEmbedding ((domain i).domRestrict (chart i))
  /-- Parabolic smooth convergence to the slice metric. -/
  metric_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4))
      (MetricFlow.SliceManifold R.flow (-a) 4),
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowMetricCoord (X (φ (κ i))).data.S.base.metric
          (t (φ (κ i))) (chart i) c)
        (limitMetricCoord (MetricFlow.SliceManifold.metric R.flow (-a) 4) c)
  /-- Smooth convergence of the potentials on the slice. -/
  potential_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4))
      (MetricFlow.SliceManifold R.flow (-a) 4),
    MapCInfConvergenceOnCompacts c.target
      (fun i z => kernelPotential (X (φ (κ i))).data.S.base.metric
        (X (φ (κ i))).kernel (t (φ (κ i))) (X (φ (κ i))).time
        (X (φ (κ i))).data.basepoint (chart i (c.symm z)))
      (fun z => potential (c.symm z))
  /-- Compact-test convergence of the actual row conjugate measures on the slice. -/
  tests : ∀ h : CompactlySupportedContinuousMap (MetricFlow.SliceManifold R.flow (-a) 4) ℝ,
    0 ≤ h → (∀ x, h x ≤ 1) →
    letI : MeasurableSpace (MetricFlow.SliceManifold R.flow (-a) 4) := borel _
    Tendsto (fun i => ∫ x, h x ∂(Measure.map Subtype.val
      ((conjugateKernelMeasure (X (φ (κ i))).data.S.base.metric
        (X (φ (κ i))).kernel (X (φ (κ i))).time
        (X (φ (κ i))).data.basepoint (t (φ (κ i)))).comap
          ((domain i).domRestrict (chart i))))) atTop
      (𝓝 (∫ x, h x ∂((riemannianVolumeMeasure (𝓡 4) (MetricFlow.SliceManifold R.flow (-a) 4)
        (MetricFlow.SliceManifold.metric R.flow (-a) 4)).withDensity
        fun x => ENNReal.ofReal ((4 * Real.pi * a)⁻¹ ^ 2 * Real.exp (-potential x)))))
  /-- The chart images of `z` converge within `C` to the point `z` of the limit. -/
  chart_tendsto : ∀ z, RowPointsConvergeWithin C κ (fun i => t (φ (κ i)))
    (fun i => chart i z) (sliceManifoldInclusion R.flow (-a) 4 z)

/-- **Child (convergence on the regular slice manifold, Bamler II Theorem 9.31 on
`ℛ* = ℛ`).** In the situation of the chart core, there is a `RowSliceRegularConvergence`
on the slice manifold `SliceManifold R.flow (-a) 4` (the regular slice `ℛ_{-a}`, four
dimensional by `SplitStaticRows.mem_range_sliceManifoldInclusion`) with its slice metric.

Source: Bamler II, `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (l.5430) and Bamler
III, `RF-30-arxiv-2.tex`, `Cor_RRstar_RR` (l.5264, `ℛ* = ℛ`), l.4552–4561 (the maps
`ψ_i : U_i → V_i` on `ℛ*`). Why it is true: Theorem 9.31 along a subsequence gives an
exhaustion `U_i ⊂ ℛ* = ℛ` by open sets and time-preserving diffeomorphisms `ψ_i` onto open
subsets of the rows with `ψ_i^* g_i → g^∞`, `ψ_i^* ∂_t → ∂_t` and the kernel densities
converging, in `C^∞_loc`, and with `ψ_i(x) → x` within `C` (Theorem 9.31(d)). The domains are
the slices `(U_i)_{-a}` (open in `ℛ_{-a}`, exhausting it), and the charts are the slices of
`ψ_i` at `-a`, read at `t_i` after the flow of `∂_t` (`t_i → -a`); they are injective smooth
embeddings on their domains, hence measurable embeddings. Since `δ_i → 0` the rows are almost
static (`SplitStaticRows.static`), so the metrics on the window `t_i + [-η, η]` converge to
the static `g^∞_{-a}`, the slice metric; the potential is `f∞` with
`v^∞ = (4π a)^{-2} e^{-f∞}` on `ℛ_{-a}`, and the potentials and the tests follow from the
density convergence (Theorem 9.31(f)) and the conjugate-kernel form of `ν^∞_{-a}`. The whole
sequence of Theorem 9.31 works for `ℛ* = ℛ`, so no diagonal argument is needed. -/
def RowSliceRegularConvergenceStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = 4, WorkingAssumptionStatement.{u} E Δ →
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
    letI : SigmaCompactSpace (MetricFlow.SliceManifold R.flow (-a) 4) :=
      sliceManifold_sigmaCompactSpace hR (-a) 4
    Nonempty (RowSliceRegularConvergence X hrows.hasRegularKernelSlab φ R C t a)

/-! ## The parent -/

/-- **The regular core over its child**, generic in `(k, Δ)`: `Limit` is the slice manifold
`SliceManifold R.flow (-a) 4` with its slice metric and inclusion, `regular_mem` is
`SplitStaticRows.mem_range_sliceManifoldInclusion`, and the remaining fields are the child. -/
theorem rowSliceRegularCore_of_children {k Δ : ℕ}
    (hconvC : RowSliceRegularConvergenceStatement.{u} E k Δ) :
    RowSliceRegularCoreStatement.{u} E k Δ := by
  intro hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a ha hA
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have _ : SigmaCompactSpace (MetricFlow.SliceManifold R.flow (-a) 4) :=
    sliceManifold_sigmaCompactSpace hR (-a) 4
  obtain ⟨P⟩ := hconvC hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs
    hconv t hage a ha hA
  have ha0 : 0 < a := by linarith [ha.1]
  exact ⟨{
    κ := P.κ
    strictMono := P.strictMono
    Limit := MetricFlow.SliceManifold R.flow (-a) 4
    topology := inferInstance
    charts := inferInstance
    smooth := inferInstance
    t2 := inferInstance
    sigmaCompact := inferInstance
    metric := MetricFlow.SliceManifold.metric R.flow (-a) 4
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
    toLimit := sliceManifoldInclusion R.flow (-a) 4
    toLimit_isEmbedding := isEmbedding_sliceManifoldInclusion R.flow (-a) 4
    toLimit_time := fun z => MetricFlow.SliceManifold.time_val z
    chart_tendsto := P.chart_tendsto
    regular_mem := fun p hp hpa =>
      hrows.mem_range_sliceManifoldInclusion hdim htime hφ hR hfc hRb hR0 hCc hCs hconv ha0 p
        hp hpa }⟩

end RicciFlow.Bamler.Structure
