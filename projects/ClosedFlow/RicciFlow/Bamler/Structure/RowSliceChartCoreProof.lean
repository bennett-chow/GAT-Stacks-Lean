/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceChartCoreCoversProof

/-! # The chart core over the regular slice and the regularity of good limits

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430) and `Thm_conv_parab_nbhd` (Theorem 9.58, l.6202); Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, `Cor_RRstar_RR` (l.5264: `ℛ* = ℛ`) and l.4552–4561, l.5742.

`rowSliceChartCore_of_children` proves the frozen `RowSliceChartCoreStatement E k Δ`,
generically in `(k, Δ)`, from two named children:

* `RowSliceGoodLimitRegularStatement` (**good limits are regular**, Theorem 9.58): along
  *every* subsequence `κ`, a within-`C` limit of row points with `r_Rm ≥ ρ` is a regular
  point of the limit flow `R`.
* `RowSliceRegularCoreStatement` (**slice convergence on `ℛ_{-a}`**, Theorem 9.31 on
  `ℛ* = ℛ`, at one slice): along a further subsequence `κ` there is a `RowSliceRegularCore`,
  i.e. every field of `RowSliceCore` except `good_limits`, and instead the image of `toLimit`
  contains the whole regular slice `ℛ_{-a}` of `R`.

**Why no diagonal subsequence is needed.** The field `good_limits` quantifies over every
further subsequence `σ`, and the smooth-convergence set `ℛ*` of Bamler II can grow when one
passes to a subsequence. But the regular part `ℛ` of `R` is intrinsic to the single metric
flow `R` (journal Definition 9.13), does not depend on any subsequence, and Theorem 9.58
puts the good limits along every subsequence into `ℛ* ⊆ ℛ`. So the child about good limits
is uniform in the subsequence, and the core child only has to cover the intrinsic `ℛ_{-a}`
(which is exactly where Theorem 9.31 gives smooth convergence, since `ℛ* = ℛ`).

Proved here: the time of a within-`C` limit of row points is the limit of the row times
(`RowPointsConvergeWithin.tendsto_time`), the passage from a regular core to a core
(`RowSliceRegularCore.toCore`), the parent, and the instances at `(2, 2)` and `(1, 3)` for
`E = ℝ⁴`.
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

/-! ## The time of a limit of row points -/

/-- **The limit time of converging row points** (journal Definition 6.10: the terminal times
converge): if the row points at the times `s n` converge within `C` to `p`, then
`s n → t(p)`. -/
theorem RowPointsConvergeWithin.tendsto_time [NeZero (Module.finrank ℝ E)]
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {h : ∀ i, (X i).HasRegularKernelSlab} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ))}
    {κ : ℕ → ℕ} {s : ℕ → ℝ} {x : ∀ n, (X (φ (κ n))).data.M} {p : R.flow.SpaceTime}
    (hp : RowPointsConvergeWithin C κ s x p) :
    Tendsto s atTop (𝓝 (p.time : ℝ)) := by
  obtain ⟨xs, hxs, hc⟩ := hp
  have h1 := hc.1
  have hs : s = fun n => ((xs n).time : ℝ) := funext fun n => ((hxs n).1).symm
  rw [hs]
  exact h1

/-! ## The regular core -/

/-- **A chart core covering the regular slice.** Every field of `RowSliceCore` except
`good_limits`; instead, the image of `toLimit` contains the regular slice `ℛ_{-a}` of the
limit flow `R` (Bamler II Theorem 9.31 on `ℛ* = ℛ`, Bamler III `Cor_RRstar_RR`). A statement
shape, not a hypothesis. -/
structure RowSliceRegularCore [NeZero (Module.finrank ℝ E)]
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
  /-- The image of `toLimit` contains the regular slice `ℛ_{-a}` of `R`. -/
  regular_mem : ∀ p ∈ R.flow.regularPart, (p.time : ℝ) = -a → p ∈ range toLimit

attribute [instance] RowSliceRegularCore.topology RowSliceRegularCore.charts
  RowSliceRegularCore.smooth RowSliceRegularCore.t2 RowSliceRegularCore.sigmaCompact

/-- **A regular core is a chart core** once the within-`C` limits of row points with
`r_Rm ≥ ρ`, along every further subsequence, are regular points at time `-a`. -/
def RowSliceRegularCore.toCore [NeZero (Module.finrank ℝ E)]
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {h : ∀ i, (X i).HasRegularKernelSlab} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ))} {t : ℕ → ℝ} {a : ℝ} (P : RowSliceRegularCore X h φ R C t a)
    (hgood : ∀ ρ : ℝ, 0 < ρ → ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ (x : ∀ i, (X (φ (P.κ (σ i)))).data.M) (p : R.flow.SpaceTime),
        (∀ i, ENNReal.ofReal ρ ≤
          curvatureRadius (X (φ (P.κ (σ i)))).data.S (x i) (t (φ (P.κ (σ i))))) →
        RowPointsConvergeWithin C (fun i => P.κ (σ i)) (fun i => t (φ (P.κ (σ i)))) x p →
        p ∈ R.flow.regularPart ∧ (p.time : ℝ) = -a) :
    RowSliceCore X h φ R C t a where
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

/-! ## The two children -/

/-- **Child (good limits are regular, Bamler II Theorem 9.58).** In the situation of the
chart core, along *every* subsequence `κ`, a within-`C` limit `p` of row points `x i` of
`X (φ (κ i))` at the times `t (φ (κ i))` with curvature radius `≥ ρ > 0` is a regular point
of the limit flow `R`.

Source: Bamler II, `synthflow31-arxiv-2.tex`, `Thm_conv_parab_nbhd` (l.6202): if
`x_i → x_∞` within the correspondence, `x_i ∈ ℛ^i`, the open parabolic neighbourhoods
`P°(x_i; D, -T⁻, T⁺)` are unscathed with `|Rm| ≤ C` there and `|B(x_i, D)| ≥ c > 0`, then
`x_∞ ∈ ℛ* ⊂ ℛ^∞`. Why it is true here: the rows are smooth closed flows, so every row point is
regular; `r_Rm ≥ ρ` gives the unscathed `P°(x_i; ρ, -ρ², ρ²)` (the times `t_i ∈ [-2, -1]`
lie inside the kernel slab, which starts at or below `-4`) with `|Rm| ≤ ρ⁻²`; the Nash entropy
floor of the rows (`SplitStaticRows.entropy`) and the curvature bound give the volume floor
`|B(x_i, ρ)| ≥ c(A) ρ⁴` (Bamler I, `HK08-arxiv-3.tex`, noncollapsing). The theorem applies
to the reindexed correspondence `C.reindex (Option.map κ)` along any subsequence `κ`, and
`ℛ* ⊆ ℛ` (Bamler II Definition 9.30), with `ℛ` the intrinsic regular part of `R`. -/
def RowSliceGoodLimitRegularStatement (E : Type uE) [NormedAddCommGroup E]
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
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ ρ : ℝ, 0 < ρ →
  ∀ (x : ∀ i, (X (φ (κ i))).data.M) (p : R.flow.SpaceTime),
    (∀ i, ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (κ i))).data.S (x i) (t (φ (κ i)))) →
    RowPointsConvergeWithin C κ (fun i => t (φ (κ i))) x p →
    p ∈ R.flow.regularPart

/-- **Child (slice convergence on the regular slice, Bamler II Theorem 9.31 on
`ℛ* = ℛ`).** In the situation of the chart core there is a regular core
(`RowSliceRegularCore`) along a further subsequence: a smooth four-manifold `Limit` embedded
by `toLimit` into the time `-a` slice of `R`, with image containing `ℛ_{-a}`, and charts
into the rows with the metric, potential and test convergence and `chart_tendsto`.

Source: Bamler II, `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (l.5430) and Bamler
III, `RF-30-arxiv-2.tex`, `Cor_RRstar_RR` (l.5264, `ℛ* = ℛ`), l.4552–4561 (the maps
`ψ_i : U_i → V_i` on `ℛ*`). Why it is true: `ℛ` is open in the natural topology and a smooth
Ricci flow spacetime of dimension four (`exists_regularChart_dim_eq_of_mem_smoothSet`), so
`Limit := ℛ_{-a}` is a smooth four-manifold (Hausdorff and σ-compact: `ℛ` is second
countable, `RegularPartSecondCountable`), and `toLimit` is its inclusion. Theorem 9.31 along
a subsequence (its atlas form `thm921_atlas_of_setting_isOpen`) gives an exhaustion
`U_i ⊂ ℛ*` and time-preserving diffeomorphisms `ψ_i` onto open subsets of the rows with
`ψ_i^* g_i → g^∞`, `ψ_i^* ∂_t → ∂_t`, and kernel densities converging, in `C^∞_loc`; the
charts are the slices of `ψ_i` at `-a`, read at `t_i` (`t_i → -a`) after the flow of `∂_t`.
Since `δ_i → 0` the rows are almost static (`SplitStaticRows.static`), so the window metrics
converge to the static `g^∞_{-a}`; the potentials and the tests follow from the density
convergence (Theorem 9.31(f)) and the conjugate kernel `(4π a)^{-2} e^{-f}` form of `ν^∞`;
`chart_tendsto` is Theorem 9.31(d) (`ψ_i(x) → x` within `C`). The whole sequence of
Theorem 9.31 works for `ℛ* = ℛ`, so no diagonal argument is needed. -/
def RowSliceRegularCoreStatement (E : Type uE) [NormedAddCommGroup E]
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
    Nonempty (RowSliceRegularCore X hrows.hasRegularKernelSlab φ R C t a)

/-! ## The parent -/

/-- **The chart core over its two children**, generic in `(k, Δ)`. The regular core along
`κ`; for a further subsequence `σ`, a good limit `p` along `κ ∘ σ` is regular (child, along
the subsequence `κ ∘ σ`) and has time `-a` (`t_i → -a`), so it lies in the image. -/
theorem rowSliceChartCore_of_children {k Δ : ℕ}
    (hreg : RowSliceGoodLimitRegularStatement.{u} E k Δ)
    (hcore : RowSliceRegularCoreStatement.{u} E k Δ) :
    RowSliceChartCoreStatement.{u} E k Δ := by
  intro hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a ha hA
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨P⟩ := hcore hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv
    t hage a ha hA
  refine ⟨P.toCore fun ρ hρ σ hσ x p hx hp => ⟨?_, ?_⟩⟩
  · exact hreg hdim hWA A X δ y hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage
      a ha hA (fun i => P.κ (σ i)) (P.strictMono.comp hσ) ρ hρ x p hx hp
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

/-! ## The two instances used downstream (`E = ℝ⁴`) -/

/-- The chart core at `(k, Δ) = (2, 2)`, used for `SplitConeLimit E 2 1 2`. -/
theorem rowSliceChartCore_two_two
    (hreg : RowSliceGoodLimitRegularStatement.{u} (EuclideanSpace ℝ (Fin 4)) 2 2)
    (hcore : RowSliceRegularCoreStatement.{u} (EuclideanSpace ℝ (Fin 4)) 2 2) :
    RowSliceChartCoreStatement.{u} (EuclideanSpace ℝ (Fin 4)) 2 2 :=
  rowSliceChartCore_of_children hreg hcore

/-- The chart core at `(k, Δ) = (1, 3)`, used for the `hBoot` leaves. -/
theorem rowSliceChartCore_one_three
    (hreg : RowSliceGoodLimitRegularStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3)
    (hcore : RowSliceRegularCoreStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3) :
    RowSliceChartCoreStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3 :=
  rowSliceChartCore_of_children hreg hcore

end RicciFlow.Bamler.Structure
