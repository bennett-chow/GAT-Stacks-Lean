/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeLink
import RicciFlow.Bamler.Structure.Prop173ConeLinkStaged
import RicciFlow.Analysis.Manifold.ArcLengthCircle
import RicciFlow.Analysis.Manifold.PullbackMetricTransfer

/-! # The cone-link charts from the cone limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_4_weaker`
(lines ~7303–7316). The frozen child `TwoSplitConeLinkChartsStatement E` (`hCharts`,
`Prop173ConeLink.lean`) follows from the cone layer `SplitConeLimitStatement E 2 1 2`
(`Thm_limit_from_almost_cone` with `k = 2`, link dimension `1`) and the working assumption
at `Δ = 2`, kept as separate named binders.

Construction. The normalized rows are split static and selfsimilar, and the slice ages
`0 - t i` lie in `[1, 2]`, so the cone layer gives a cone limit `S`. One circle component of
the compact link is parametrized by arc length, `γ : ℝ → Link` of period `ℓ`. The row charts
are `S.chart i ∘ Φ`, with `Φ (θ, r, u) = S.cone (γ θ, r, u)`.

* Subsequence, entropy, age, time, periodicity, open domains, exhaustion, smoothness and the
  convergence of coordinates and potentials are proved here.
* Open children: `ArcLengthCircleStatement` (generic), `ConeSectorGeometryStatement`
  (smoothness and isometry of `Φ` on the limit), `PullbackMetricTransferStatement` (generic)
  and `ConeSectorTestsStatement` (truncated chart domains and the measure transfer).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Manifold
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The cone sector map -/

/-- The `ℝ²` factor of polar coordinates as a Euclidean vector. -/
def splitPair (u : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u.1, u.2]

theorem splitPair_zero (u : ℝ × ℝ) : splitPair u 0 = u.1 := by simp [splitPair]

theorem splitPair_one (u : ℝ × ℝ) : splitPair u 1 = u.2 := by simp [splitPair]

theorem norm_splitPair_sq (u : ℝ × ℝ) : ‖splitPair u‖ ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, splitPair_zero, splitPair_one]

/-- The cone sector map `(θ, r, u) ↦ S.cone (γ θ, r, u)` of a link parametrization `γ`. -/
def coneSectorMap {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (S : SplitConeLimit 2 1 X y t)
    (γ : ℝ → S.Link) (p : TwoSplitConeModel) : S.Limit :=
  S.cone (γ p.1, p.2.1, splitPair p.2.2)

/-! ## Children -/

/-- **Child (geometry of the cone sector map).** For an arc-length parametrization `γ` of a
link circle, the cone sector map is smooth off the vertex and pulls the limit metric back to
`dr² + r² dθ² + du₁² + du₂²`. True: near `p` with `r > 0`, for the link chart `c` at `γ θ`,
`Φ = F_c ∘ ψ` with `F_c z = S.cone (c⁻¹ z₁, z₂, z₃)` smooth (`cone_smooth`) and
`ψ (θ, r, u) = (c (γ θ), r, u)` smooth; by the chain rule and `cone_isometry` the pullback of
the limit metric at `v` is `v_r² + r² g^N(γ' v_θ, γ' v_θ) + |v_u|²`, and `γ` has unit speed. -/
def ConeSectorGeometryStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (S : SplitConeLimit 2 1 X y t) (ℓ : ℝ) (γ : ℝ → S.Link),
    IsArcLengthCircle S.linkMetric ℓ γ →
    ContMDiffOn 𝓘(ℝ, TwoSplitConeModel) (𝓡 4) ∞ (coneSectorMap S γ) {p | 0 < p.2.1} ∧
    ∀ p : TwoSplitConeModel, 0 < p.2.1 → ∀ v : TwoSplitConeModel,
      S.metric.inner (coneSectorMap S γ p)
          (mfderiv 𝓘(ℝ, TwoSplitConeModel) (𝓡 4) (coneSectorMap S γ) p v)
          (mfderiv 𝓘(ℝ, TwoSplitConeModel) (𝓡 4) (coneSectorMap S γ) p v) =
        twoSplitConeQuadratic p v

/-- **Child (truncated sector domains and test convergence).** True: take
`domain i = {θ ∈ [0, ℓ), r > ε i} ∩ Φ⁻¹ (S.domain i)` with `ε i → 0` slowly. The chart
`S.chart i ∘ Φ` is injective and continuous there, so it is a measurable embedding by
Lusin–Souslin (`MeasurableSet.image_of_continuousOn_injOn`). By `cone_measure` and the
volume identity of `γ`, the limit Gaussian measure on `Φ (sector)` is the pushforward of
`twoSplitConeMeasure ℓ W∞ τ∞`. A test `h` is cut off continuously near `r = 0` and near the
`θ`-cut and transported to `S.Limit` (where `Φ` is a homeomorphism onto an open set on compact
pieces); `S.tests` gives convergence of the cut-off integrals, while the cone density `~ r`
bounds the vertex region by `O(ε²)`, the `θ`-cut region is `O(η)`, and the row masses there
are bounded through `S.tests` on compact neighbourhoods (diagonally in `ε i`). -/
def ConeSectorTestsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (S : SplitConeLimit 2 1 X y t) (ℓ : ℝ) (γ : ℝ → S.Link),
    IsArcLengthCircle S.linkMetric ℓ γ →
    ∃ domain : ℕ → Set TwoSplitConeModel,
      (∀ i, domain i ⊆ ({p | 0 < p.2.1} ∩ coneSectorMap S γ ⁻¹' S.domain i) ∩
        {p | p.1 ∈ Ico 0 ℓ}) ∧
      (∀ i, MeasurableEmbedding ((domain i).domRestrict (S.chart i ∘ coneSectorMap S γ))) ∧
      ∀ h : CompactlySupportedContinuousMap TwoSplitConeModel ℝ, 0 ≤ h → (∀ p, h p ≤ 1) →
        Tendsto (fun i => ∫ p, h p ∂(Measure.map Subtype.val
          ((conjugateKernelMeasure (X (S.subsequence i)).data.S.base.metric
            (X (S.subsequence i)).kernel (X (S.subsequence i)).time
            (X (S.subsequence i)).data.basepoint (t (S.subsequence i))).comap
              ((domain i).domRestrict (S.chart i ∘ coneSectorMap S γ))))) atTop
          (𝓝 (∫ p, h p ∂twoSplitConeMeasure ℓ S.entropy S.age))

/-! ## Uniform convergence on compact sets from chartwise convergence -/

/-- Chartwise `C^∞` convergence on compact subsets of chart targets gives uniform convergence
on compact subsets of the manifold. -/
theorem eventually_abs_sub_le_of_mapCInf {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : ℕ → N → ℝ} {f₀ : N → ℝ}
    (h : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N,
      MapCInfConvergenceOnCompacts c.target (fun i z => f i (c.symm z)) (fun z => f₀ (c.symm z)))
    {K : Set N} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ K, |f i x - f₀ x| ≤ ε := by
  refine hK.induction_on (p := fun s => ∀ᶠ i in atTop, ∀ x ∈ s, |f i x - f₀ x| ≤ ε)
    (Eventually.of_forall fun _ _ hx => absurd hx (notMem_empty _))
    (fun s s' hss' hs' => hs'.mono fun _ hi x hx => hi x (hss' hx))
    (fun s s' hs hs' => (hs.and hs').mono fun _ hi x hx => hx.elim (hi.1 x) (hi.2 x)) ?_
  intro x _
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c.open_target (c x)
    (c.map_source (mem_chart_source _ x))
  have hsub : Metric.closedBall (c x) (r / 2) ⊆ c.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨k0, hk0⟩ := h c (chart_mem_atlas _ x) _ (isCompact_closedBall _ _) hsub 0 ε hε
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c x) (r / 2), mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
  · exact c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball |>.mem_nhds
      ⟨mem_chart_source _ x, Metric.mem_ball_self (by linarith)⟩
  · refine eventually_atTop.mpr ⟨k0, fun k hk z hz => ?_⟩
    have hb := hk0 k hk 0 le_rfl (c z) (Metric.ball_subset_closedBall hz.2)
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, c.left_inv hz.1,
      Real.norm_eq_abs] at hb
    exact hb

/-! ## Assembly -/

/-- **The cone-link charts from the cone limit, over named children.** -/
theorem twoSplitConeLinkCharts_of_coneLimit
    (hCone : SplitConeLimitStatement.{u} E 2 1 2)
    (hW : WorkingAssumptionStatement.{u} E 2)
    (hArc : ArcLengthCircleStatement.{u})
    (hGeom : ConeSectorGeometryStatement.{u} E)
    (hPull : PullbackMetricTransferStatement.{uE, u})
    (hTests : ConeSectorTestsStatement.{u} E) :
    TwoSplitConeLinkChartsStatement.{u} E := by
  intro hdim A X δ y hrows t ht
  have hss : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint := fun i => by rw [hrows.time_eq i]; exact hrows.selfsimilar i
  have hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2 := fun i => by
    rw [hrows.time_eq i]
    exact ⟨by linarith [(ht i).2], by linarith [(ht i).1]⟩
  obtain ⟨S⟩ := hCone hdim (by norm_num) hW A X δ y hrows.toSplitStaticRows hss t hage
  obtain ⟨ℓ, γ, -, hγ⟩ := hArc S.Link S.linkMetric (Classical.choice S.link_nonempty)
  obtain ⟨hΦs, hΦiso⟩ := hGeom X y t S ℓ γ hγ
  obtain ⟨D, hDsub, hDemb, hDtests⟩ := hTests X y t S ℓ γ hγ
  set Φ := coneSectorMap S γ with hΦdef
  have hU : IsOpen {p : TwoSplitConeModel | 0 < p.2.1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hΦc : ContinuousOn Φ {p | 0 < p.2.1} := hΦs.continuousOn
  have hΦimg : ∀ K : Set TwoSplitConeModel, IsCompact K → K ⊆ {p | 0 < p.2.1} →
      IsCompact (Φ '' K) := fun K hK hKs => hK.image_of_continuousOn (hΦc.mono hKs)
  have hchart : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) S.Limit, ∀ K ⊆ c.target, IsCompact K →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K, ∀ v w : EuclideanSpace ℝ (Fin 4),
        ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |((X (S.subsequence i)).data.S.base.metric (t (S.subsequence i))).inner
            (S.chart i (c.symm z)) (mfderiv (𝓡 4) 𝓘(ℝ, E) (S.chart i ∘ c.symm) z v)
            (mfderiv (𝓡 4) 𝓘(ℝ, E) (S.chart i ∘ c.symm) z w) -
          S.metric.inner (c.symm z) (mfderiv (𝓡 4) (𝓡 4) c.symm z v)
            (mfderiv (𝓡 4) (𝓡 4) c.symm z w)| ≤ ε := by
    intro c hc K hKc hK ε hε
    obtain ⟨η, hη, hconv⟩ := S.metric_converges c hc K hKc hK
    obtain ⟨k0, hk0⟩ := hconv 0 ε hε
    refine eventually_atTop.mpr ⟨k0, fun k hk z hz v w hv hw => ?_⟩
    have hb := hk0 k hk 0 le_rfl (0, z, v, w)
      ⟨⟨by linarith, hη.le⟩, hz, mem_closedBall_zero_iff.mpr hv,
        mem_closedBall_zero_iff.mpr hw⟩
    simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, rowMetricCoord, limitMetricCoord,
      add_zero, Real.norm_eq_abs] using hb
  have hmet := hPull TwoSplitConeModel E 4 S.Limit S.metric
    (fun i => (X (S.subsequence i)).data.M)
    (fun i => (X (S.subsequence i)).data.S.base.metric (t (S.subsequence i))) S.chart S.domain
    S.domain_open S.exhausts S.chart_smooth hchart Φ _ hU hΦs
  refine ⟨{
    subsequence := S.subsequence
    strictMono := S.strictMono
    entropy := S.entropy
    entropy_converges := S.entropy_converges
    length := ℓ
    length_pos := hγ.length_pos
    age := S.age
    age_pos := S.age_pos
    time_converges := S.age_converges.neg.congr fun i => by rw [hrows.time_eq]; ring
    chart := fun i => S.chart i ∘ Φ
    periodic := fun i p => by
      change S.chart i (S.cone (γ (p.1 + ℓ), p.2.1, splitPair p.2.2)) =
        S.chart i (S.cone (γ p.1, p.2.1, splitPair p.2.2))
      rw [hγ.periodic p.1]
    openDomain := fun i => {p | 0 < p.2.1} ∩ Φ ⁻¹' S.domain i
    openDomain_open := fun i => hΦc.isOpen_inter_preimage hU (S.domain_open i)
    openDomain_subset := fun i => inter_subset_left
    exhausts := fun K hK hKs => (S.exhausts _ (hΦimg K hK hKs)).mono fun i hi p hp =>
      ⟨hKs hp, hi (mem_image_of_mem Φ hp)⟩
    smooth := fun i => (S.chart_smooth i).comp (hΦs.mono inter_subset_left) fun p hp => hp.2
    metric_converges := fun K hK hKs ε hε => (hmet K hKs hK ε hε).mono fun i hi p hp v => by
      have h := hi p hp v
      rw [hΦiso p (hKs hp) v] at h
      exact h
    coordinate_converges := fun K hK hKs ε hε => by
      have h0 := eventually_abs_sub_le_of_mapCInf
        (f := fun i x => y (S.subsequence i) 0 (t (S.subsequence i)) (S.chart i x))
        (f₀ := S.coordinate 0) (S.coordinate_converges 0) (hΦimg K hK hKs) hε
      have h1 := eventually_abs_sub_le_of_mapCInf
        (f := fun i x => y (S.subsequence i) 1 (t (S.subsequence i)) (S.chart i x))
        (f₀ := S.coordinate 1) (S.coordinate_converges 1) (hΦimg K hK hKs) hε
      filter_upwards [h0, h1] with i hi0 hi1 p hp
      have hc := S.cone_coordinate (γ p.1, p.2.1, splitPair p.2.2) (hKs hp)
      have k0 : S.coordinate 0 (Φ p) = p.2.2.1 := (hc 0).trans (splitPair_zero _)
      have k1 : S.coordinate 1 (Φ p) = p.2.2.2 := (hc 1).trans (splitPair_one _)
      have e0 := hi0 (Φ p) (mem_image_of_mem Φ hp)
      have e1 := hi1 (Φ p) (mem_image_of_mem Φ hp)
      rw [k0] at e0
      rw [k1] at e1
      exact ⟨e0, e1⟩
    potential_converges := fun K hK hKs ε hε => by
      have h0 := eventually_abs_sub_le_of_mapCInf
        (f := fun i x => kernelPotential (X (S.subsequence i)).data.S.base.metric
          (X (S.subsequence i)).kernel (t (S.subsequence i)) (X (S.subsequence i)).time
          (X (S.subsequence i)).data.basepoint (S.chart i x))
        (f₀ := S.potential) S.potential_converges (hΦimg K hK hKs) hε
      filter_upwards [h0] with i hi p hp
      have hc := S.cone_potential (γ p.1, p.2.1, splitPair p.2.2) (hKs hp)
      have key : S.potential (Φ p) = twoSplitConePotential S.entropy S.age p := by
        change S.potential (S.cone (γ p.1, p.2.1, splitPair p.2.2)) = _
        rw [hc, twoSplitConePotential, norm_splitPair_sq]
        ring
      have e := hi (Φ p) (mem_image_of_mem Φ hp)
      rw [key, hrows.time_eq] at e
      exact e
    domain := D
    domain_subset := hDsub
    chart_embedding := hDemb
    tests := fun h h0 h1 => by simpa only [hrows.time_eq] using hDtests h h0 h1 }⟩

/-- **The level-staged cone-link charts at `Δ = 3`, over the same children.** -/
theorem twoSplitConeLinkChartsStaged_three
    (hArc : ArcLengthCircleStatement.{u})
    (hGeom : ConeSectorGeometryStatement.{u} E)
    (hPull : PullbackMetricTransferStatement.{uE, u})
    (hTests : ConeSectorTestsStatement.{u} E) :
    TwoSplitConeLinkChartsStagedStatement.{u} E 3 :=
  fun hW _ _ _ _ _ hCone =>
    twoSplitConeLinkCharts_of_coneLimit hCone hW hArc hGeom hPull hTests

end RicciFlow.Bamler.Structure
