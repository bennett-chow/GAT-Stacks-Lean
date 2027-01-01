/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FrontierGen

/-! # The staged cone-link charts of Proposition 17.3, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_4_weaker`
(lines 7303–7316; line 7312 uses `Thm_limit_from_almost_cone` with `k = n - 2` at `Δ = 2`).

This file ports the four-dimensional assembly `twoSplitConeLinkCharts_of_coneLimit`
(`Prop173ConeLinkChartsProof.lean`) and its staged form `twoSplitConeLinkChartsStaged_three'`
(`ConeLimitEngineConePrime.lean`) to dimension `n`, with `k = n - 2` split coordinates. The
cone limit `S` with a one-dimensional compact link is given by the diagonal cone premise
`SplitConeLimitStatementGen' E n (n - 2) 1 2`; one circle component of the link is
parametrized by arc length, `γ`, and the row charts are `S.chart i ∘ Φ` with
`Φ (θ, r, u) = S.cone (γ θ, r, u)`. In dimension `n` the split factor is already the
Euclidean `ℝ^{n-2}`, so no polar pairing (`splitPair`) is needed.

Proved here:

* `NormalizedSplitRowsGen.toSplitStaticRows`;
* `nSplitConeLinkCharts_of_coneLimitGen'` (the charts over named children);
* `nSplitConeLinkChartsStagedGen_three'` (the frozen staged statement at `Δ = 3`).

Children: the dimension-free `ArcLengthCircleStatement` and
`PullbackMetricTransferStatement` (reused), and the dimension-`n` ports
`NConeSectorGeometryStatementGen` and `NConeSectorTestsStatementGen` of
`ConeSectorGeometryStatement` and `ConeSectorTestsStatement`.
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

/-- Normalized rows with `k` coordinates are split static rows with `k` coordinates. -/
theorem NormalizedSplitRowsGen.toSplitStaticRows {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (h : NormalizedSplitRowsGen k A X δ y) :
    SplitStaticRows k A X δ y where
  tolerance_pos := h.tolerance_pos
  tolerance_tendsto := h.tolerance_tendsto
  tolerance_le := h.tolerance_le
  kernel_start i := by rw [h.time_eq i]; exact h.kernel_start i
  regular i := by rw [h.time_eq i]; exact h.regular i
  entropy := h.entropy
  split i := by rw [h.time_eq i]; exact h.split i
  static := h.static

/-! ## The cone sector map -/

/-- The cone sector map `(θ, r, u) ↦ S.cone (γ θ, r, u)` of a link parametrization `γ`. -/
def nConeSectorMap {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (S : SplitConeLimitGen n k 1 X y t)
    (γ : ℝ → S.Link) (p : NSplitConeModel k) : S.Limit :=
  S.cone (γ p.1, p.2.1, p.2.2)

/-! ## Children -/

/-- **Child (geometry of the cone sector map), dimension `n`.** Port of
`ConeSectorGeometryStatement` (Bamler III, `Thm_limit_from_almost_cone`, lines 5742–5777, as
used at line 7316). For an arc-length parametrization `γ` of a link circle, the cone sector
map is smooth off the vertex and pulls the limit metric back to `dr² + r² dθ² + |du|²`.

Why true: near `p` with `r > 0`, for the link chart `c` at `γ θ`, `Φ = F_c ∘ ψ` with
`F_c z = S.cone (c⁻¹ z₁, z₂, z₃)` smooth (`cone_smooth`) and `ψ (θ, r, u) = (c (γ θ), r, u)`
smooth; by the chain rule and `cone_isometry` the pullback of the limit metric at `v` is
`v_r² + r² g^N(γ' v_θ, γ' v_θ) + |v_u|²`, and `γ` has unit speed. Nothing depends on `n`
beyond the model `𝓡 n` and the factor `ℝ^{n-2}`. -/
def NConeSectorGeometryStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (S : SplitConeLimitGen n (n - 2) 1 X y t) (ℓ : ℝ) (γ : ℝ → S.Link),
    IsArcLengthCircle S.linkMetric ℓ γ →
    ContMDiffOn 𝓘(ℝ, NSplitConeModel (n - 2)) (𝓡 n) ∞ (nConeSectorMap S γ)
        {p | 0 < p.2.1} ∧
    ∀ p : NSplitConeModel (n - 2), 0 < p.2.1 → ∀ v : NSplitConeModel (n - 2),
      S.metric.inner (nConeSectorMap S γ p)
          (mfderiv 𝓘(ℝ, NSplitConeModel (n - 2)) (𝓡 n) (nConeSectorMap S γ) p v)
          (mfderiv 𝓘(ℝ, NSplitConeModel (n - 2)) (𝓡 n) (nConeSectorMap S γ) p v) =
        nSplitConeQuadratic p v

/-- **Child (truncated sector domains and test convergence), dimension `n`.** Port of
`ConeSectorTestsStatement` (Bamler III, `Thm_limit_from_almost_cone`, lines 5742–5777, and
the `𝔽`-convergence at line 7316).

Why true (`2 ≤ n`, so `n = (n - 2) + 2` and the limit normalization `(4πτ)^{-n/2}` is the
factor `(4πτ)^{-((n-2)+2)/2}` of `nSplitConeDensity`): take
`domain i = {θ ∈ [0, ℓ), r > ε i} ∩ Φ⁻¹ (S.domain i)` with `ε i → 0` slowly. The chart
`S.chart i ∘ Φ` is injective and continuous there, so it is a measurable embedding by
Lusin–Souslin. By `cone_measure` (density `max r 0 · (4πτ)^{-n/2} e^{-f∞}`, link dimension
one) and the volume identity of `γ`, the limit Gaussian measure on `Φ (sector)` is the
pushforward of `nSplitConeMeasure (n - 2) ℓ W∞ τ∞`. A test is cut off near `r = 0` and the
`θ`-cut and transported to `S.Limit`; `S.tests` gives convergence of the cut-off integrals,
the cone density `~ r` bounds the vertex region, and the row masses near the cut are bounded
through `S.tests` on compact neighbourhoods (diagonally in `ε i`). As in dimension four. -/
def NConeSectorTestsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (S : SplitConeLimitGen n (n - 2) 1 X y t) (ℓ : ℝ) (γ : ℝ → S.Link),
    IsArcLengthCircle S.linkMetric ℓ γ →
    ∃ domain : ℕ → Set (NSplitConeModel (n - 2)),
      (∀ i, domain i ⊆ ({p | 0 < p.2.1} ∩ nConeSectorMap S γ ⁻¹' S.domain i) ∩
        {p | p.1 ∈ Ico 0 ℓ}) ∧
      (∀ i, MeasurableEmbedding
        ((domain i).domRestrict (S.chart i ∘ nConeSectorMap S γ))) ∧
      ∀ h : CompactlySupportedContinuousMap (NSplitConeModel (n - 2)) ℝ, 0 ≤ h →
        (∀ p, h p ≤ 1) →
        Tendsto (fun i => ∫ p, h p ∂(Measure.map Subtype.val
          ((conjugateKernelMeasure (X (S.subsequence i)).data.S.base.metric
            (X (S.subsequence i)).kernel (X (S.subsequence i)).time
            (X (S.subsequence i)).data.basepoint (t (S.subsequence i))).comap
              ((domain i).domRestrict (S.chart i ∘ nConeSectorMap S γ))))) atTop
          (𝓝 (∫ p, h p ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age))

/-! ## Assembly -/

/-- **The cone-link charts in dimension `n` from the diagonal cone limit**
(`(n - 2) + 2 = n`), over named children. Port of `twoSplitConeLinkCharts_of_coneLimit'`. -/
theorem nSplitConeLinkCharts_of_coneLimitGen' {n : ℕ}
    (hCone : SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2)
    (hW : WorkingAssumptionStatement.{u} E 2)
    (hArc : ArcLengthCircleStatement.{u})
    (hGeom : NConeSectorGeometryStatementGen.{u} E n)
    (hPull : PullbackMetricTransferStatement.{uE, u})
    (hTests : NConeSectorTestsStatementGen.{u} E n) :
    NSplitConeLinkChartsStatementGen.{u} E n := by
  intro hdim hn A X δ y hrows t ht
  have hss : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
      (X i).data.basepoint := fun i => by rw [hrows.time_eq i]; exact hrows.selfsimilar i
  have hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2 := fun i => by
    rw [hrows.time_eq i]
    exact ⟨by linarith [(ht i).2], by linarith [(ht i).1]⟩
  obtain ⟨S⟩ := hCone (Nat.sub_add_cancel hn) hdim (by omega) hW A X δ y
    hrows.toSplitStaticRows hss t hage
  obtain ⟨ℓ, γ, -, hγ⟩ := hArc S.Link S.linkMetric (Classical.choice S.link_nonempty)
  obtain ⟨hΦs, hΦiso⟩ := hGeom X y t S ℓ γ hγ
  obtain ⟨D, hDsub, hDemb, hDtests⟩ := hTests hn X y t S ℓ γ hγ
  set Φ := nConeSectorMap S γ with hΦdef
  have hU : IsOpen {p : NSplitConeModel (n - 2) | 0 < p.2.1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hΦc : ContinuousOn Φ {p | 0 < p.2.1} := hΦs.continuousOn
  have hΦimg : ∀ K : Set (NSplitConeModel (n - 2)), IsCompact K → K ⊆ {p | 0 < p.2.1} →
      IsCompact (Φ '' K) := fun K hK hKs => hK.image_of_continuousOn (hΦc.mono hKs)
  have hchart : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) S.Limit, ∀ K ⊆ c.target, IsCompact K →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K, ∀ v w : EuclideanSpace ℝ (Fin n),
        ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |((X (S.subsequence i)).data.S.base.metric (t (S.subsequence i))).inner
            (S.chart i (c.symm z)) (mfderiv (𝓡 n) 𝓘(ℝ, E) (S.chart i ∘ c.symm) z v)
            (mfderiv (𝓡 n) 𝓘(ℝ, E) (S.chart i ∘ c.symm) z w) -
          S.metric.inner (c.symm z) (mfderiv (𝓡 n) (𝓡 n) c.symm z v)
            (mfderiv (𝓡 n) (𝓡 n) c.symm z w)| ≤ ε := by
    intro c hc K hKc hK ε hε
    obtain ⟨η, hη, hconv⟩ := S.metric_converges c hc K hKc hK
    obtain ⟨k0, hk0⟩ := hconv 0 ε hε
    refine eventually_atTop.mpr ⟨k0, fun k hk z hz v w hv hw => ?_⟩
    have hb := hk0 k hk 0 le_rfl (0, z, v, w)
      ⟨⟨by linarith, hη.le⟩, hz, mem_closedBall_zero_iff.mpr hv,
        mem_closedBall_zero_iff.mpr hw⟩
    simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, rowMetricCoord, limitMetricCoord,
      add_zero, Real.norm_eq_abs] using hb
  have hmet := hPull (NSplitConeModel (n - 2)) E n S.Limit S.metric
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
      change S.chart i (S.cone (γ (p.1 + ℓ), p.2.1, p.2.2)) =
        S.chart i (S.cone (γ p.1, p.2.1, p.2.2))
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
      have hj : ∀ j : Fin (n - 2), ∀ᶠ i in atTop, ∀ x ∈ Φ '' K,
          |y (S.subsequence i) j (t (S.subsequence i)) (S.chart i x) - S.coordinate j x| ≤
            ε := fun j =>
        eventually_abs_sub_le_of_mapCInf
          (f := fun i x => y (S.subsequence i) j (t (S.subsequence i)) (S.chart i x))
          (f₀ := S.coordinate j) (S.coordinate_converges j) (hΦimg K hK hKs) hε
      filter_upwards [eventually_all.2 hj] with i hi p hp j
      have kj : S.coordinate j (Φ p) = p.2.2 j :=
        S.cone_coordinate (γ p.1, p.2.1, p.2.2) (hKs hp) j
      have e := hi j (Φ p) (mem_image_of_mem Φ hp)
      rw [kj] at e
      exact e
    potential_converges := fun K hK hKs ε hε => by
      have h0 := eventually_abs_sub_le_of_mapCInf
        (f := fun i x => kernelPotential (X (S.subsequence i)).data.S.base.metric
          (X (S.subsequence i)).kernel (t (S.subsequence i)) (X (S.subsequence i)).time
          (X (S.subsequence i)).data.basepoint (S.chart i x))
        (f₀ := S.potential) S.potential_converges (hΦimg K hK hKs) hε
      filter_upwards [h0] with i hi p hp
      have key : S.potential (Φ p) = nSplitConePotential S.entropy S.age p :=
        S.cone_potential (γ p.1, p.2.1, p.2.2) (hKs hp)
      have e := hi (Φ p) (mem_image_of_mem Φ hp)
      rw [key, hrows.time_eq] at e
      exact e
    domain := D
    domain_subset := hDsub
    chart_embedding := hDemb
    tests := fun h h0 h1 => by simpa only [hrows.time_eq] using hDtests h h0 h1 }⟩

/-- **The staged cone-link charts in dimension `n` at `Δ = 3`**, over the same children as
`nSplitConeLinkCharts_of_coneLimitGen'`. Port of `twoSplitConeLinkChartsStaged_three'`. -/
theorem nSplitConeLinkChartsStagedGen_three' (n : ℕ)
    (hArc : ArcLengthCircleStatement.{u})
    (hGeom : NConeSectorGeometryStatementGen.{u} E n)
    (hPull : PullbackMetricTransferStatement.{uE, u})
    (hTests : NConeSectorTestsStatementGen.{u} E n) :
    NSplitConeLinkChartsStagedStatementGen'.{u} E n 3 :=
  fun hW _ _ _ _ _ hCone =>
    nSplitConeLinkCharts_of_coneLimitGen' hCone hW hArc hGeom hPull hTests

end RicciFlow.Bamler.Structure
