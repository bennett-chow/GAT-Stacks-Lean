/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxSlice
import RicciFlow.Bamler.Structure.RowSliceGenCharts
import RicciFlow.Bamler.Structure.ConeLimitRowSlicePresentation
import RicciFlow.Bamler.Structure.ConeLimitGenShellTransport

/-! # The dimension-`n` row-slice presentation over A's three chart leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(l.5742); Bamler II, Theorems 9.31 and 9.58, journal Theorem 6.20. The dimension-`n` port of
the presentation chain `ConeLimitRowSlicePresentation`, `ConeLimitRowSliceDiagonalCharts`,
`ConeLimitRowSliceChartCovers` and `ConeLimitRowSliceGoodPoints` (the GoodPoints/ChartCovers
glue, not ported in A's `RowSliceGenCharts`):

* `RowSliceCoreGen.Covers`, `RowSliceCoreGen.toPresentation`, `RowSlicePresentationGen.ofComp`;
* `rowSliceChartCoversGen_of_children` (the covering over good-point compactness and A's
  `RowSliceCoreLocalChartsStatementGen'`);
* `rowSliceGoodPointsSubconvergeGen_of_pointKernelLimit` (over A's
  `RowSlicePointKernelLimitStatementGen'`), with the ball radius
  `potentialSublevelCenterBoundGen n A G + √(4 Hₙ) + 1` (job 3's
  `exists_center_near_of_potential_le_gen`);
* `rowSliceDiagonalChartsGen_of_children`, `rowSlicePresentationGen_of_diagonalCharts`, and
  `rowSlicePresentationGen_of_leaves` over A's three drafts
  `RowSliceChartCoreStatementGen'`, `RowSlicePointKernelLimitStatementGen'`,
  `RowSliceCoreLocalChartsStatementGen'`.

The intermediate statements (`RowSliceChartCoversStatementGen'`,
`RowSliceGoodPointsSubconvergeStatementGen'`, `RowSliceDiagonalChartsStatementGen'`) are the
four-dimensional ones with `finrank E = n`, `0 < n`, `RowSliceCoreGen n` and
`RowSlicePresentationGen n`; all are proved here over the three leaves. Reused by term:
`SplitStaticRows.comp`, `SplitStaticRows.entropy_mem`, `SplitStaticRows.kernelSlabPairLimit`,
`RowPointsConvergeWithin`, `ClosedUnitRicciSource.kernelSlabConjugate_support_eq_univ`,
`conjugateFlowConvergesWithinOnCompacts_reindex_congr`.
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
open Module (finrank)
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Subsequences of presentations -/

/-- A presentation of the rows `X ∘ ψ` is a presentation of `X` along `ψ ∘ subsequence`. -/
def RowSlicePresentationGen.ofComp {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (P : RowSlicePresentationGen n (fun i => X (ψ i)) (fun i => t (ψ i))) :
    RowSlicePresentationGen n X t where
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

/-! ## The chart core with its covering -/

/-- The uniform row-side covering of a chart core (the field `covers` of
`RowSlicePresentation`). -/
def RowSliceCoreGen.Covers {n : ℕ} [NeZero (Module.finrank ℝ E)]
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {h : ∀ i, (X i).HasRegularKernelSlab} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ))} {t : ℕ → ℝ} {a : ℝ} (P : RowSliceCoreGen n X h φ R C t a) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ G : ℝ, ∃ K : Set P.Limit, IsCompact K ∧
    ∀ᶠ i in atTop, ∀ x : (X (φ (P.κ i))).data.M,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (P.κ i))).data.S x (t (φ (P.κ i))) →
      kernelPotential (X (φ (P.κ i))).data.S.base.metric (X (φ (P.κ i))).kernel
        (t (φ (P.κ i))) (X (φ (P.κ i))).time (X (φ (P.κ i))).data.basepoint x ≤ G →
      ∃ z ∈ K, z ∈ P.domain i ∧ P.chart i z = x

/-- A chart core with its covering, along rows whose entropies and ages converge, is a
presentation along `φ ∘ κ`. -/
def RowSliceCoreGen.toPresentation {n : ℕ} [NeZero (Module.finrank ℝ E)]
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {h : ∀ i, (X i).HasRegularKernelSlab} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ))} {t : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (P : RowSliceCoreGen n X h φ R C t a)
    (hcov : P.Covers) {W : ℝ} (hW : Tendsto (fun i => (X i).entropy) atTop (𝓝 W))
    (hage : Tendsto (fun i => (X i).time - t i) atTop (𝓝 a)) :
    RowSlicePresentationGen n X t where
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
def RowSliceChartCoversStatementGen' (E : Type uE) [NormedAddCommGroup E]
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
    ∀ P : RowSliceCoreGen n X hrows.hasRegularKernelSlab φ R C t a, P.Covers

/-! ## The covering child -/

/-- **Child (compactness of good row points, Bamler I Theorem 7.2 and Bamler II
Theorem 6.49).** In the situation of the covering child, row points along any `φ ∘ κ`, at
the slices, with curvature radius `≥ ρ` and potential `≤ G`, converge within `C` along a
further subsequence.

Source: Bamler III, `RF-30-arxiv-2.tex`, l.5742; Bamler II, Theorem 6.49 (points whose
backward kernels stay at bounded `W₁`-distance from those of a converging sequence
subconverge within `C`). Why it is true: the rows have entropy `≥ -A` and a lower scalar
curvature bound on `[t_i - 1, 0]` (the kernel slab has length `≥ 4`), so the Gaussian upper
bound `K(x₀,0; x, t_i) ≤ C(A) τ^{-2} exp(-d²_{t_i}(x, z_i)/(Cτ))` with `τ = -t_i ∈ [1, 2]`
and `z_i` an `H`-centre of the basepoint turns `f(x) ≤ G` into `d_{t_i}(x, z_i) ≤ D(A, G)`.
Then `d_{W₁}(ν_{x;s}, ν_{x₀,0;s}) ≤ D + √(H τ)` for `s ≤ t_i` (monotonicity of `W₁`), the
basepoints converge to the point of the singleton slice of `R` at `0`, the correspondence
spaces are complete and separable, and `R` is future continuous; so Bamler II's compactness
of conjugate heat flows within `C` gives a limit flow, generated by a point `p` at time
`-a`. The curvature-radius hypothesis is not needed and only weakens the child. -/
def RowSliceGoodPointsSubconvergeStatementGen' (E : Type uE) [NormedAddCommGroup E]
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
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ ρ : ℝ, 0 < ρ → ∀ G : ℝ,
  ∀ x : ∀ i, (X (φ (κ i))).data.M,
    (∀ i, ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (κ i))).data.S (x i) (t (φ (κ i)))) →
    (∀ i, kernelPotential (X (φ (κ i))).data.S.base.metric (X (φ (κ i))).kernel
      (t (φ (κ i))) (X (φ (κ i))).time (X (φ (κ i))).data.basepoint (x i) ≤ G) →
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ p : R.flow.SpaceTime,
      RowPointsConvergeWithin C (fun i => κ (τ i)) (fun i => t (φ (κ (τ i))))
        (fun i => x (τ i)) p

/-- **The covering child over its two children.** A failure of the covering at `(ρ, G)`
gives, along a compact exhaustion `K_n` of the limit slice, strictly increasing rows `σ n`
and good points `x_n` with no chart preimage in `K_n ∩ domain`. They subconverge within `C`
(`RowSliceGoodPointsSubconvergeStatement`) to some `p`, which is `toLimit z` by
`good_limits`; for `K_m ∈ 𝓝 z` the local charts (`RowSliceCoreLocalChartsStatement`) make
`x_n` a chart image of a point of `K_m ⊆ K_n` for large `n`, a contradiction. -/
theorem rowSliceChartCoversGen_of_children {n k Δ : ℕ}
    (hcpt : RowSliceGoodPointsSubconvergeStatementGen'.{u} E n k Δ)
    (hloc : RowSliceCoreLocalChartsStatementGen'.{u} E n k Δ) :
    RowSliceChartCoversStatementGen'.{u} E n k Δ := by
  intro hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a ha
    hA P ρ hρ G
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  by_contra hne
  have hbad : ∀ K : Set P.Limit, IsCompact K → ∀ N : ℕ, ∃ i ≥ N,
      ∃ x : (X (φ (P.κ i))).data.M,
        ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (P.κ i))).data.S x (t (φ (P.κ i))) ∧
        kernelPotential (X (φ (P.κ i))).data.S.base.metric (X (φ (P.κ i))).kernel
          (t (φ (P.κ i))) (X (φ (P.κ i))).time (X (φ (P.κ i))).data.basepoint x ≤ G ∧
        ∀ z ∈ K, z ∈ P.domain i → P.chart i z ≠ x := by
    intro K hK N
    have h1 := Filter.not_eventually.mp fun h => hne ⟨K, hK, h⟩
    rw [Filter.frequently_atTop] at h1
    obtain ⟨i, hi, hx⟩ := h1 N
    push Not at hx
    exact ⟨i, hi, hx⟩
  have : LocallyCompactSpace P.Limit :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) P.Limit
  let Kx : CompactExhaustion P.Limit := CompactExhaustion.choice P.Limit
  choose ι hι x hxρ hxG hxK using fun n N => hbad (Kx n) (Kx.isCompact n) N
  let s : ℕ → ℕ := fun n => Nat.rec 0 (fun m sm => ι m sm + 1) n
  let σ : ℕ → ℕ := fun n => ι n (s n)
  have hσ : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have hs : s (n + 1) = ι n (s n) + 1 := rfl
    have := hι (n + 1) (s (n + 1))
    change ι n (s n) < ι (n + 1) (s (n + 1))
    omega
  let xs : ∀ n, (X (φ (P.κ (σ n)))).data.M := fun n => x n (s n)
  obtain ⟨τ, hτ, p, hp⟩ := hcpt hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C
    hCc hCs hconv t hage a ha hA (fun n => P.κ (σ n)) (P.strictMono.comp hσ) ρ hρ G xs
    (fun n => hxρ n (s n)) (fun n => hxG n (s n))
  obtain ⟨z, rfl⟩ := P.good_limits ρ hρ (fun n => σ (τ n)) (hσ.comp hτ) (fun n => xs (τ n)) _
    (fun n => hxρ (τ n) (s (τ n))) hp
  obtain ⟨m, hm⟩ := Kx.exists_mem_nhds z
  have hev := hloc hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t
    hage a ha hA P ρ hρ z (Kx m) hm (fun n => σ (τ n)) (hσ.comp hτ) (fun n => xs (τ n))
    (fun n => hxρ (τ n) (s (τ n))) hp
  obtain ⟨n, ⟨w, hw, hwd, hwx⟩, hn⟩ := (hev.and (eventually_ge_atTop m)).exists
  exact hxK (τ n) (s (τ n)) w (Kx.subset (hn.trans (hτ.id_le n)) hw) hwd hwx

/-! ## Good row points -/

/-- The radius of the balls carrying half of the pole kernel around good row points. -/
def rowGoodBallRadiusGen (n : ℕ) (A G : ℝ) : ℝ :=
  potentialSublevelCenterBoundGen n A G + Real.sqrt (4 * Hn n) + 1

namespace ClosedUnitRicciSource
variable [NeZero (Module.finrank ℝ E)]

/-- **Good row points carry half of the pole kernel in a fixed ball.** On an actual
regular unit row (dimension `n = finrank E`), the ball of radius
`rowGoodBallRadiusGen (finrank ℝ E) A G` about a point of
a slice `s ∈ [-2, -1]` of the kernel-slab pair with potential at most `G` has mass at least
`1/2` for the pole kernel: the point lies within `potentialSublevelCenterBound A G` of an
Hₙ-center, whose closed ball of radius `√(2 H₄ (-s))` has mass at least `1/2`. -/
theorem half_le_kernelSlabPair_ball_gen (A G : ℝ)
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4)) (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ) (h : X.HasRegularKernelSlab)
    (s : (X.kernelSlabPair h).times) (hs : (s : ℝ) ∈ Icc (-2 : ℝ) (-1))
    (w : (X.kernelSlabPair h).flow.Slice s)
    (hf : kernelPotential X.data.S.base.metric X.kernel s X.time X.data.basepoint w.val ≤ G) :
    ENNReal.ofReal (1 / 2) ≤ ((X.kernelSlabPair h).conjugate.probability s :
      Measure ((X.kernelSlabPair h).flow.Slice s))
        (Metric.ball w (rowGoodBallRadiusGen (finrank ℝ E) A G)) := by
  have hf0 : kernelPotential X.data.S.base.metric X.kernel s 0 X.data.basepoint w.val ≤ G := by
    rw [← htime]
    exact hf
  obtain ⟨z, hz, hzd⟩ := X.exists_center_near_of_potential_le_gen
    (Nat.pos_of_ne_zero (NeZero.ne _)) A G htime hδ ha hJ hN
    hstatic hs w.val hf0
  let s' : Icc X.kernelStart X.time := s
  have hhalf := hz.half_le_closedBall X.isKernel s'.2.1 le_rfl
  have hiso := (X.kernelSlabConjugate h).restrictSupport_isometry s'
  have hme := (X.kernelSlabConjugate h).restrictSupport_measurableEmbedding s'
  have hmap := ofConjugateHeatFlowSupport_map_probability (X.kernelSlabConjugate h) s'
  let Y := (X.kernelSlabFlow h).Slice s'
  let wv : Y := w.val
  have hball : ((X.kernelSlabPair h).conjugate.probability s :
      Measure ((X.kernelSlabPair h).flow.Slice s))
        (Metric.ball w (rowGoodBallRadiusGen (finrank ℝ E) A G)) =
      conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint (s' : ℝ)
        (Metric.ball wv (rowGoodBallRadiusGen (finrank ℝ E) A G) : Set Y) := by
    rw [← X.kernelSlabConjugate_probability h s', ← hmap]
    refine Eq.trans ?_ (hme.map_apply _ _).symm
    exact congrArg _ (hiso.preimage_ball w _).symm
  rw [hball]
  let D := potentialSublevelCenterBoundGen (Module.finrank ℝ E) A G
  let r₀ := Real.sqrt (2 * (Hn (Module.finrank ℝ E) * (X.time - s)))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hr₀ : r₀ ≤ Real.sqrt (4 * Hn (Module.finrank ℝ E)) := by
    have hts : X.time - (s : ℝ) ≤ 2 := by linarith only [hs.1, htime]
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_nonneg (sub_nonneg.mpr hts) (Hn_pos (Module.finrank ℝ E)).le]
  have hsub : riemannianClosedBallOf (X.data.S.base.metric s) z r₀ ⊆
      (Metric.ball wv (rowGoodBallRadiusGen (finrank ℝ E) A G) : Set Y) := by
    intro q hq
    change riemannianEDistOf (X.data.S.base.metric s) z q ≤ ENNReal.ofReal r₀ at hq
    let qv : Y := q
    let zv : Y := z
    have hzq : edist zv qv ≤ ENNReal.ofReal r₀ := hq
    have hzw : edist zv wv ≤ ENNReal.ofReal D :=
      (ENNReal.le_ofReal_iff_toReal_le (edist_ne_top _ _) hD).mpr hzd
    change qv ∈ Metric.ball wv (rowGoodBallRadiusGen (finrank ℝ E) A G)
    rw [Metric.mem_ball, ← edist_lt_ofReal]
    calc edist qv wv ≤ edist qv zv + edist zv wv := edist_triangle _ _ _
      _ ≤ ENNReal.ofReal r₀ + ENNReal.ofReal D := by
        rw [edist_comm]
        exact add_le_add hzq hzw
      _ = ENNReal.ofReal (r₀ + D) := (ENNReal.ofReal_add (Real.sqrt_nonneg _) hD).symm
      _ < ENNReal.ofReal (rowGoodBallRadiusGen (finrank ℝ E) A G) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by
          have := Real.sqrt_nonneg (4 * Hn (Module.finrank ℝ E))
          dsimp only [rowGoodBallRadiusGen]
          linarith only [hD, this])]
        dsimp only [rowGoodBallRadiusGen]
        linarith only [hr₀]
  exact (ENNReal.ofReal_le_of_le_toReal hhalf).trans (measure_mono hsub)

end ClosedUnitRicciSource

/-! ## The parent -/

/-- **Compactness of good row points over the kernel-limit child.** The good row points carry
half of the pole kernel in balls of a fixed radius (`half_le_kernelSlabPair_ball`), so journal
Theorem 6.20 under the ball-mass bound gives a further subsequence along which their backward
kernels converge within `C` to a concentrated conjugate heat flow `μ` on the open past of `-a`;
by `RowSlicePointKernelLimitStatement` it is the backward kernel of a point `p`, and the points
converge within `C` to `p`. -/
theorem rowSliceGoodPointsSubconvergeGen_of_pointKernelLimit {n k Δ : ℕ}
    (hchild : RowSlicePointKernelLimitStatementGen'.{u} E n k Δ) :
    RowSliceGoodPointsSubconvergeStatementGen'.{u} E n k Δ := by
  intro hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a ha
    hA κ hκ ρ hρ G x hxρ hxG
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hslab := hrows.hasRegularKernelSlab
  have ht2 : ∀ i, t i ∈ Icc (-2 : ℝ) (-1) := fun i => by
    have h := hage i
    rw [htime i] at h
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  have hks : ∀ i, (X i).kernelStart ≤ t i := fun i => by
    have hks0 := hrows.kernel_start i
    have hδ := hrows.tolerance_le i
    have hδ0 := hrows.tolerance_pos i
    have hinv : 4 ≤ (δ i)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hδ0]
      linarith only [hδ]
    simp only [splittingStart, one_pow, mul_one, htime i, zero_sub] at hks0
    linarith only [hks0, hinv, (ht2 i).1]
  have htmem : ∀ i, t i ∈ Icc (X i).kernelStart (X i).time := fun i =>
    ⟨hks i, by rw [htime i]; linarith only [(ht2 i).2]⟩
  let Sup : ∀ n, Set (((X (φ (κ n))).kernelSlabFlow (hslab (φ (κ n)))).Slice
      ⟨t (φ (κ n)), htmem _⟩) := fun n =>
    (((X (φ (κ n))).kernelSlabConjugate (hslab (φ (κ n)))).probability ⟨t (φ (κ n)), htmem _⟩ :
      Measure (((X (φ (κ n))).kernelSlabFlow (hslab (φ (κ n)))).Slice
        ⟨t (φ (κ n)), htmem _⟩)).support
  have hsupp : ∀ n, x n ∈ Sup n := fun n => by
    change x n ∈ (((X (φ (κ n))).kernelSlabConjugate (hslab (φ (κ n)))).probability
      ⟨t (φ (κ n)), htmem _⟩ : Measure (((X (φ (κ n))).kernelSlabFlow (hslab (φ (κ n)))).Slice
        ⟨t (φ (κ n)), htmem _⟩)).support
    rw [ClosedUnitRicciSource.kernelSlabConjugate_support_eq_univ (X (φ (κ n))) (hslab _)
      ⟨t (φ (κ n)), htmem _⟩ (by
        change t (φ (κ n)) < _
        rw [htime]
        linarith only [(ht2 (φ (κ n))).2])]
    exact mem_univ _
  let xs₀ : ∀ n, ((X (φ (κ n))).kernelSlabPair (hslab (φ (κ n)))).flow.SpaceTime :=
    fun n => ⟨⟨t (φ (κ n)), htmem _⟩, (⟨x n, hsupp n⟩ : ↥(Sup n))⟩
  have hT : Tendsto t atTop (𝓝 (-a)) := by
    have h := (tendsto_const_nhds (x := (0 : ℝ))).sub hA
    simp only [htime, zero_sub, neg_neg] at h
    exact h
  have hQ := hconv.comp_strictMono hκ
  have hH : ∀ o : Option ℕ, (rowSlabFamily X hslab φ R (o.map κ)).flow.IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) := by
    intro o
    cases o with
    | none => exact (hRb ∅ (empty_subset _)).concentrated
    | some n =>
      exact ((X (φ (κ n))).kernelSlabFlow_isHConcentrated (hslab _)).restrictSupport _
  have hneg : -a ∈ Iic (0 : ℝ) := by
    change -a ≤ 0
    linarith only [ha.1]
  obtain ⟨κ', hκ', μ, hvar, hμ⟩ := hQ.exists_kernelFlowFrom_limit_of_ballMass
    (ordConnected_Iic (a := (0 : ℝ))) hH (fun n => (xs₀ n).time) (tlim := -a)
    (hT.comp (hφ.comp hκ).tendsto_atTop) hneg ⟨-a - 1, by
      change -a - 1 ≤ 0
      linarith only [ha.1], by linarith only⟩ (fun n => (xs₀ n).point)
    (R := rowGoodBallRadiusGen (finrank ℝ E) A G) (m := ENNReal.ofReal (1 / 2))
    (ENNReal.ofReal_pos.mpr (by norm_num)) (Eventually.of_forall fun n =>
      ClosedUnitRicciSource.half_le_kernelSlabPair_ball_gen A G (X (φ (κ n))) (htime _)
        ⟨hrows.tolerance_pos _, hrows.tolerance_le _⟩ (hrows.kernel_start _)
        (hrows.regular _) (hrows.entropy _) (hrows.static _) (hslab _) (xs₀ n).time
        (ht2 _) (xs₀ n).point (hxG n))
  have ha' : -a ∈ R.times := by
    rw [hR]
    exact hneg
  let σ : ℕ → ℕ := fun n => κ (κ' n)
  have hconv' := conjugateFlowConvergesWithinOnCompacts_reindex_congr
    (P := rowSlabFamily X hslab φ R) (C := C) (f := fun o => (o.map κ').map κ)
    (g := Option.map σ) (funext fun o => by cases o <;> rfl)
    (S' := fun o => (rowSlabFamily X hslab φ R (o.map σ)).times ∩
      Iio (o.elim (-a) fun n => ((xs₀ (κ' n)).time : ℝ)))
    (hS' := fun _ => inter_subset_left) (funext fun o => by cases o <;> rfl)
    (μ' := fun o => match o with
      | none => μ
      | some n => MetricFlow.kernelFlowFrom _ (xs₀ (κ' n)).time (xs₀ (κ' n)).point
          inter_subset_left fun _ hs => hs.2.le)
    (fun o => by cases o <;> exact HEq.rfl) hμ
  obtain ⟨p, hp⟩ := hchild hdim hn hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs
    hconv t hage a ha hA σ (hκ.comp hκ') ρ hρ G (fun n => xs₀ (κ' n)) (fun _ => rfl)
    (fun n => hxρ (κ' n)) (fun n => hxG (κ' n)) ha' μ hvar
    (conjugateFlowConvergesWithinOnCompacts_reindex_congr (P := rowSlabFamily X hslab φ R)
      (C := C) rfl rfl (fun o => by cases o <;> exact HEq.rfl) hconv')
  refine ⟨κ', hκ', ⟨⟨-a, ha'⟩, p⟩, ?_⟩
  unfold RowPointsConvergeWithin
  refine ⟨fun n => xs₀ (κ' n), fun _ => ⟨rfl, rfl⟩, ?_⟩
  rw [MetricFlow.Correspondence.pointConvergesWithin_iff]
  refine ⟨hT.comp (hφ.comp (hκ.comp hκ')).tendsto_atTop, ?_⟩
  refine conjugateFlowConvergesWithinOnCompacts_reindex_congr rfl
    (funext fun o => by cases o <;> rfl) (fun o => ?_) hconv'
  cases o with
  | none => exact heq_of_eq hp
  | some n => exact HEq.rfl

/-! ## The diagonal charts and the presentation -/

/-- **Child (diagonal charts, Bamler II Theorems 9.31 and 9.58).** Along every
subsequence `ψ` of the rows on which the unit entropies converge to `W` and the slice
ages converge to `a ∈ [1, 2]`, a further subsequence carries a `RowSlicePresentation`.

Source: Bamler III, `RF-30-arxiv-2.tex`, the setting of Subsection 15.1 (l.4552–4561,
the diffeomorphisms `ψ_i : U_i → V_i` of Bamler II Theorem 9.31 describing smooth
convergence on `R*`) and the first sentence of the proof of `Thm_limit_from_almost_cone`
(l.5742). Why it is true: every subsequence of the rows again satisfies the hypotheses,
so it has an `𝔽`-converging further subsequence (Bamler II, Theorem 7.6, as in
`exists_kernelSlabPair_limit`). The time `-a` slice of `R*` is a smooth
four-manifold (dimension `n` since the rows are noncollapsed). The charts of
Theorem 9.31, restricted to that slice and composed with the row time `t_i → -a`, give
`chart`, `exhausts`, `metric_converges` (the limit is static on `R` because the rows
are almost static with `δ_i → 0`, so `Ric → 0` locally smoothly), `potential_converges`
and `tests` (smooth convergence of the conjugate heat kernels on `R*`). `covers` is
Theorem 9.58 (`thm924`): good row points with `f ≤ G` stay at bounded distance from the
`H`-centres (Gaussian bounds), subconverge, and their limits lie in `R*` with
`r_Rm ≥ ρ`, which is a compact subset of the slice. -/
def RowSliceDiagonalChartsStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  KernelSlabPairLimit X hrows.hasRegularKernelSlab →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ W a : ℝ, a ∈ Icc (1 : ℝ) 2 →
    Tendsto (fun i => (X (ψ i)).entropy) atTop (𝓝 W) →
    Tendsto (fun i => (X (ψ i)).time - t (ψ i)) atTop (𝓝 a) →
    ∃ P : RowSlicePresentationGen n X t, ∃ κ : ℕ → ℕ, StrictMono κ ∧ P.subsequence = ψ ∘ κ

/-- **The diagonal-charts child over the chart core and the covering.** Along `ψ` the rows
`X ∘ ψ` are split static rows; their kernel-slab pairs have an `𝔽`-limit `(φ, R, C)`
(`exists_kernelSlabPair_limit`); the chart core along `φ ∘ κ` with its covering is a
presentation of `X ∘ ψ`, hence of `X` along `ψ ∘ φ ∘ κ`. -/
theorem rowSliceDiagonalChartsGen_of_children {n k Δ : ℕ}
    (hcore : RowSliceChartCoreStatementGen'.{u} E n k Δ)
    (hcov : RowSliceChartCoversStatementGen'.{u} E n k Δ) :
    RowSliceDiagonalChartsStatementGen'.{u} E n k Δ := by
  intro hdim hn hWA A X δ y hrows htime hself _ t hage ψ hψ W a ha hW hA
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hrows' := hrows.comp hψ
  have htime' : ∀ i, (X (ψ i)).time = 0 := fun i => htime (ψ i)
  obtain ⟨φ, hφ, R, hR, hfc, hRb, hR0, C, hCc, hCs, hconv⟩ :=
    hrows'.kernelSlabPairLimit htime'
  obtain ⟨P⟩ := hcore hdim hn hWA A _ _ _ hrows' htime' (fun i => hself (ψ i)) φ hφ R hR hfc hRb
    hR0 C hCc hCs hconv (fun i => t (ψ i)) (fun i => hage (ψ i)) a ha hA
  have hP := hcov hdim hn hWA A _ _ _ hrows' htime' (fun i => hself (ψ i)) φ hφ R hR hfc hRb
    hR0 C hCc hCs hconv (fun i => t (ψ i)) (fun i => hage (ψ i)) a ha hA P
  exact ⟨RowSlicePresentationGen.ofComp hψ (P.toPresentation hφ (one_pos.trans_le ha.1) hP hW hA),
    fun i => φ (P.κ i), hφ.comp P.strictMono, rfl⟩

/-- **The presentation child over the diagonal-charts child.** The entropies and the
ages subconverge (Bolzano–Weierstrass in `[-A, 0] × [1, 2]`); the diagonal charts along
that subsequence give the presentation. -/
theorem rowSlicePresentationGen_of_diagonalCharts {n k Δ : ℕ}
    (hcharts : RowSliceDiagonalChartsStatementGen'.{u} E n k Δ) :
    RowSlicePresentationStatementGen'.{u} E n k Δ := by
  intro hdim hn hWA A X δ y hrows htime hself hpair t hage
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hb : Bornology.IsBounded (Icc (-A) 0 ×ˢ Icc (1 : ℝ) 2) :=
    (isCompact_Icc.prod isCompact_Icc).isBounded
  obtain ⟨⟨W, a⟩, hWa, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded hb
    (x := fun i => ((X i).entropy, (X i).time - t i))
    (fun i => ⟨hrows.entropy_mem i, hage i⟩)
  have hclosed : IsClosed (Icc (-A) 0 ×ˢ Icc (1 : ℝ) 2) := isClosed_Icc.prod isClosed_Icc
  have hmem : (W, a) ∈ Icc (-A) 0 ×ˢ Icc (1 : ℝ) 2 := hclosed.closure_eq ▸ hWa
  obtain ⟨P, -⟩ := hcharts hdim hn hWA A X δ y hrows htime hself hpair t hage ψ hψ W a hmem.2
    (hlim.fst_nhds) (hlim.snd_nhds)
  exact ⟨P⟩

/-- **The dimension-`n` row-slice presentation over A's three chart leaves.** -/
theorem rowSlicePresentationGen_of_leaves {n k Δ : ℕ}
    (hcore : RowSliceChartCoreStatementGen'.{u} E n k Δ)
    (hker : RowSlicePointKernelLimitStatementGen'.{u} E n k Δ)
    (hloc : RowSliceCoreLocalChartsStatementGen'.{u} E n k Δ) :
    RowSlicePresentationStatementGen'.{u} E n k Δ :=
  rowSlicePresentationGen_of_diagonalCharts (rowSliceDiagonalChartsGen_of_children hcore
    (rowSliceChartCoversGen_of_children
      (rowSliceGoodPointsSubconvergeGen_of_pointKernelLimit hker) hloc))

end RicciFlow.Bamler.Structure
