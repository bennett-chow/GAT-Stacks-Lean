/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeSectorTruncationProof
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # The row masses near the vertex of the cone sector, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5777, the cone density `~ r`), as used in the proof of
`Prop_eps_reg_codim_4_weaker` (line 7316).

Proved here:

* `eventually_measure_lt_of_tests` (generic): if measures `μ i` converge to an outer regular
  measure `ν`, finite on compacts, on compactly supported continuous tests with values in
  `[0, 1]`, and `ν` charges some compact set, then `μ i K < c` eventually whenever `K` is
  compact and `ν K < c`. The proof uses an Urysohn majorant of `K` inside an open set of
  `ν`-mass `< c`; a second Urysohn majorant of positive limit mass makes the row lintegrals
  eventually finite, so that the Bochner integrals of the tests determine them;
* the limit Gaussian measure `(4πτ)^{-n/2} e^{-f∞} dg∞` is locally finite and charges a
  compact set;
* `nConeSectorRowVertexGen_proved`: the frozen `NConeSectorRowVertexStatementGen E n`. The row
  masses of `{r ≤ b}` in the ball of radius `R` lie under the limit row masses of the compact
  set `K = Φ ([0, ℓ] × [a, b] × closedBall 0 R)`, whose limit Gaussian mass is, by the measure
  identity and the injectivity of the cone map, at most the cone measure of a ball intersected
  with `{r ≤ b}`; this is small for small `b` (`nSplitConeMeasure_vertex_small`), uniformly in
  `a`.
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

/-! ## Upper bounds on compact sets from test convergence -/

/-- A function with values `≤ 1` integrates to at most the mass of its topological support. -/
theorem lintegral_ofReal_le_measure_tsupport {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (m : Measure α) {h : α → ℝ}
    (h1 : ∀ x, h x ≤ 1) : ∫⁻ x, ENNReal.ofReal (h x) ∂m ≤ m (tsupport h) := by
  calc ∫⁻ x, ENNReal.ofReal (h x) ∂m ≤ ∫⁻ x, (tsupport h).indicator 1 x ∂m := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ tsupport h
        · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (h1 x)
        · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, ENNReal.ofReal_zero]
    _ = m (tsupport h) := lintegral_indicator_one (isClosed_tsupport h).measurableSet

/-- A function equal to `1` on a measurable set `s` integrates to at least the mass of `s`. -/
theorem measure_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] (m : Measure α)
    {h : α → ℝ} {s : Set α} (hs : MeasurableSet s) (hh : EqOn h 1 s) :
    m s ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂m := by
  rw [← lintegral_indicator_one hs]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, Pi.one_apply, hh hx, Pi.one_apply, ENNReal.ofReal_one]
  · rw [indicator_of_notMem hx]
    exact zero_le

/-- **Upper bounds on compact sets from test convergence.** See the module docstring. -/
theorem eventually_measure_lt_of_tests {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.OuterRegular] [IsFiniteMeasureOnCompacts ν] (μ : ℕ → Measure X)
    (htests : ∀ h : CompactlySupportedContinuousMap X ℝ, 0 ≤ h → (∀ x, h x ≤ 1) →
      Tendsto (fun i => ∫ x, h x ∂μ i) atTop (𝓝 (∫ x, h x ∂ν)))
    {K₀ : Set X} (hK₀ : IsCompact K₀) (hK₀pos : 0 < ν K₀)
    {K : Set X} (hK : IsCompact K) {c : ℝ≥0∞} (hc : ν K < c) :
    ∀ᶠ i in atTop, μ i K < c := by
  obtain ⟨U, hKU, hUo, hUc⟩ := K.exists_isOpen_lt_of_lt c hc
  obtain ⟨φ, hφK, hφU, hφc, hφ01⟩ := exists_continuous_one_zero_of_isCompact hK
    hUo.isClosed_compl (disjoint_compl_right_iff_subset.2 hKU)
  obtain ⟨ψ, hψK, -, hψc, hψ01⟩ := exists_continuous_one_zero_of_isCompact
    (hφc.isCompact.union hK₀) isClosed_empty (disjoint_empty _)
  let Φ : CompactlySupportedContinuousMap X ℝ := ⟨φ, hφc⟩
  let Ψ : CompactlySupportedContinuousMap X ℝ := ⟨ψ, hψc⟩
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => (hφ01 x).1
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x => (hψ01 x).1
  have hΦ1 : ∀ x, Φ x ≤ 1 := fun x => (hφ01 x).2
  have hΨ1 : ∀ x, Ψ x ≤ 1 := fun x => (hψ01 x).2
  have hconv : ∀ (h : CompactlySupportedContinuousMap X ℝ), (∀ x, 0 ≤ h x) →
      ∀ m : Measure X, ∫ x, h x ∂m = (∫⁻ x, ENNReal.ofReal (h x) ∂m).toReal :=
    fun h hpos m =>
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpos) h.continuous.aestronglyMeasurable
  have hpos : ∀ h : CompactlySupportedContinuousMap X ℝ, (∀ x, 0 ≤ h x) → 0 ≤ h :=
    fun h hh => CompactlySupportedContinuousMap.le_def.2 fun x => by simpa using hh x
  -- the majorant `Ψ` has positive finite limit mass, so the row lintegrals are eventually finite
  have hΨν_top : ∫⁻ x, ENNReal.ofReal (Ψ x) ∂ν ≠ ⊤ :=
    ((lintegral_ofReal_le_measure_tsupport ν hΨ1).trans_lt hψc.isCompact.measure_lt_top).ne
  have hΨν_pos : 0 < ∫⁻ x, ENNReal.ofReal (Ψ x) ∂ν :=
    hK₀pos.trans_le (measure_le_lintegral_ofReal ν hK₀.isClosed.measurableSet
      fun x hx => hψK (Or.inr hx))
  have hΨlim : 0 < ∫ x, Ψ x ∂ν := by
    rw [hconv Ψ hΨ0]
    exact ENNReal.toReal_pos hΨν_pos.ne' hΨν_top
  have hΨev : ∀ᶠ i in atTop, ∫⁻ x, ENNReal.ofReal (Ψ x) ∂μ i ≠ ⊤ := by
    filter_upwards [(htests Ψ (hpos Ψ hΨ0) hΨ1).eventually (eventually_gt_nhds hΨlim)]
      with i hi
    rw [hconv Ψ hΨ0] at hi
    exact (ENNReal.toReal_pos_iff.1 hi).2.ne
  have hφψ : ∀ x, Φ x ≤ Ψ x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [show Ψ x = 1 from hψK (Or.inl hx)]
      exact hΦ1 x
    · rw [show Φ x = 0 from image_eq_zero_of_notMem_tsupport hx]
      exact hΨ0 x
  have hΦev : ∀ᶠ i in atTop, ∫⁻ x, ENNReal.ofReal (Φ x) ∂μ i ≠ ⊤ :=
    hΨev.mono fun i hi => ne_top_of_le_ne_top hi
      (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hφψ x))
  -- the limit mass of `Φ` is below `c`
  have hΦνU : ∫⁻ x, ENNReal.ofReal (Φ x) ∂ν ≤ ν U := by
    calc ∫⁻ x, ENNReal.ofReal (Φ x) ∂ν ≤ ∫⁻ x, U.indicator 1 x ∂ν := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ U
          · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hΦ1 x)
          · rw [indicator_of_notMem hx, show Φ x = 0 from hφU hx, ENNReal.ofReal_zero]
      _ = ν U := lintegral_indicator_one hUo.measurableSet
  have hΦν_top : ∫⁻ x, ENNReal.ofReal (Φ x) ∂ν ≠ ⊤ :=
    ne_top_of_le_ne_top (hUc.trans_le le_top).ne hΦνU
  have hlim : Tendsto (fun i => ENNReal.ofReal (∫ x, Φ x ∂μ i)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (Φ x) ∂ν)) := by
    have := ENNReal.tendsto_ofReal (htests Φ (hpos Φ hΦ0) hΦ1)
    rwa [hconv Φ hΦ0 ν, ENNReal.ofReal_toReal hΦν_top] at this
  filter_upwards [hΦev, (tendsto_order.1 hlim).2 c (hΦνU.trans_lt hUc)] with i hi hic
  rw [hconv Φ hΦ0, ENNReal.ofReal_toReal hi] at hic
  exact (measure_le_lintegral_ofReal (μ i) hK.isClosed.measurableSet hφK).trans_lt hic

/-! ## The limit Gaussian measure -/

section Limit
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The density of the limit Gaussian measure is continuous. -/
theorem limitGaussianDensity_continuous (S : SplitConeLimitGen n k 1 X y t) :
    Continuous fun x => heatNormalizationGen n S.age * Real.exp (-S.potential x) :=
  continuous_const.mul (Real.continuous_exp.comp S.potential_smooth.continuous.neg)

/-- The limit Gaussian measure `(4πτ)^{-n/2} e^{-f∞} dg∞` is locally finite. -/
theorem limitGaussian_isLocallyFiniteMeasure (S : SplitConeLimitGen n k 1 X y t) :
    letI : MeasurableSpace S.Limit := borel S.Limit
    IsLocallyFiniteMeasure ((riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
      fun x => ENNReal.ofReal (heatNormalizationGen n S.age * Real.exp (-S.potential x))) := by
  let _ : MeasurableSpace S.Limit := borel S.Limit
  have _ : BorelSpace S.Limit := ⟨rfl⟩
  have _ := riemannianVolumeMeasure_isLocallyFiniteMeasure (I := 𝓡 n) S.metric
  exact IsLocallyFiniteMeasure.withDensity_ofReal (limitGaussianDensity_continuous S)

/-- The limit Gaussian measure charges a compact set. -/
theorem limitGaussian_exists_compact_pos (S : SplitConeLimitGen n k 1 X y t) :
    letI : MeasurableSpace S.Limit := borel S.Limit
    ∃ K₀ : Set S.Limit, IsCompact K₀ ∧
      0 < ((riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
        fun x => ENNReal.ofReal (heatNormalizationGen n S.age * Real.exp (-S.potential x)))
          K₀ := by
  let _ : MeasurableSpace S.Limit := borel S.Limit
  have _ : BorelSpace S.Limit := ⟨rfl⟩
  have _ : LocallyCompactSpace S.Limit :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) S.Limit
  have _ := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 n) S.metric
  obtain ⟨K₀, hK₀, hK₀n⟩ := exists_compact_mem_nhds
    (S.cone (S.link_nonempty.some, 1, 0))
  refine ⟨K₀, hK₀, pos_iff_ne_zero.2 fun h0 => ?_⟩
  have hm : AEMeasurable (fun x => ENNReal.ofReal
      (heatNormalizationGen n S.age * Real.exp (-S.potential x)))
      (riemannianVolumeMeasure (𝓡 n) S.Limit S.metric) :=
    (limitGaussianDensity_continuous S).measurable.ennreal_ofReal.aemeasurable
  rw [withDensity_apply_eq_zero' hm] at h0
  have hset : {x : S.Limit | ENNReal.ofReal
      (heatNormalizationGen n S.age * Real.exp (-S.potential x)) ≠ 0} ∩ K₀ = K₀ := by
    refine inter_eq_right.2 fun x _ => ?_
    have hτ : 0 < 4 * Real.pi * S.age := by
      have := S.age_pos
      positivity
    have hN : 0 < heatNormalizationGen n S.age :=
      Real.rpow_pos_of_pos (inv_pos.2 hτ) _
    exact (ENNReal.ofReal_pos.2 (mul_pos hN (Real.exp_pos _))).ne'
  rw [hset] at h0
  exact (Measure.measure_pos_of_nonempty_interior _
    ⟨_, mem_interior_iff_mem_nhds.2 hK₀n⟩).ne' h0

end Limit

/-! ## The row vertex estimate -/

/-- **The row masses near the vertex, dimension `n`** (Bamler III,
`Thm_limit_from_almost_cone`, lines 5742–5777, the cone density `~ r`, as used at line 7316):
the frozen `NConeSectorRowVertexStatementGen E n`. -/
theorem nConeSectorRowVertexGen_proved (n : ℕ) : NConeSectorRowVertexStatementGen.{u} E n := by
  intro hn X y t S ℓ γ hγ hMeas R η hη
  let _ : MeasurableSpace S.Limit := borel S.Limit
  have _ : BorelSpace S.Limit := ⟨rfl⟩
  have _ : LocallyCompactSpace S.Limit :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) S.Limit
  have _ : TopologicalSpace.MetrizableSpace S.Limit := Manifold.metrizableSpace (𝓡 n) S.Limit
  have _ := limitGaussian_isLocallyFiniteMeasure S
  obtain ⟨K₀, hK₀, hK₀pos⟩ := limitGaussian_exists_compact_pos S
  set ν := nSplitConeMeasure (n - 2) ℓ S.entropy S.age with hνdef
  set c : ℝ≥0∞ := min η 1 with hcdef
  have hc0 : 0 < c := lt_min hη one_pos
  have hctop : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set M := max ℓ (max 1 R) with hMdef
  obtain ⟨b0, hb0, hb0ν⟩ := nSplitConeMeasure_vertex_small (k := n - 2) (ℓ := ℓ)
    (W := S.entropy) S.age_pos M (ENNReal.half_pos hc0.ne')
  refine ⟨min b0 1, lt_min hb0 one_pos, fun a ha => ?_⟩
  set b := min b0 1 with hbdef
  have hbb0 : b ≤ b0 := min_le_left _ _
  have hb1 : b ≤ 1 := min_le_right _ _
  set box : Set (NSplitConeModel (n - 2)) :=
    Icc 0 ℓ ×ˢ (Icc a b ×ˢ Metric.closedBall 0 R) with hboxdef
  have hboxpos : box ⊆ {p | 0 < p.2.1} := fun p hp => lt_of_lt_of_le ha hp.2.1.1
  set K := nConeSectorMap S γ '' box with hKdef
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).image_of_continuousOn
      ((nConeSectorMap_continuousOn S hγ).mono hboxpos)
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  -- `K` lies in the image of the sector
  have hKsec : K ⊆ nConeSectorMap S γ '' nConeSector (n - 2) ℓ := by
    rintro _ ⟨p, hp, rfl⟩
    rcases eq_or_lt_of_le hp.1.2 with h | h
    · refine ⟨(0, p.2), ⟨lt_of_lt_of_le ha hp.2.1.1, le_rfl, hγ.length_pos⟩, ?_⟩
      have hγℓ : γ ℓ = γ 0 := by simpa using hγ.periodic 0
      change S.cone (γ 0, p.2.1, p.2.2) = S.cone (γ p.1, p.2.1, p.2.2)
      rw [h, hγℓ]
    · exact ⟨p, ⟨lt_of_lt_of_le ha hp.2.1.1, hp.1.1, h⟩, rfl⟩
  -- the limit mass of `K` is small
  set A : Set (NSplitConeModel (n - 2)) := Metric.closedBall 0 M ∩ {p | p.2.1 ≤ b0}
    with hAdef
  set Z : Set (NSplitConeModel (n - 2)) := (nConeSector (n - 2) ℓ)ᶜ with hZdef
  have hsecm : MeasurableSet (nConeSector (n - 2) ℓ) :=
    (measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurable_fst measurableSet_Ico)
  have hAm : MeasurableSet A :=
    Metric.isClosed_closedBall.measurableSet.inter
      (measurableSet_le measurable_snd.fst measurable_const)
  have hZm : MeasurableSet Z := hsecm.compl
  have hZ0 : ν Z = 0 := by
    rw [hνdef, nSplitConeMeasure, withDensity_apply _ hZm]
    rw [setLIntegral_congr_fun hZm (g := fun _ => 0) fun p hp => ?_, lintegral_zero]
    simp only [hZdef, nConeSector, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, not_and_or] at hp
    rcases hp with hr | hθ
    · simp only [nSplitConeDensity, max_eq_right (not_lt.mp hr), mul_zero, ENNReal.ofReal_zero]
    · simp only [nSplitConeDensity, indicator_of_notMem hθ, zero_mul, ENNReal.ofReal_zero]
  have hpt : ∀ p : NSplitConeModel (n - 2),
      K.indicator 1 (nConeSectorMap S γ p) ≤
        (A ∪ Z).indicator (1 : NSplitConeModel (n - 2) → ℝ≥0∞) p := by
    intro p
    by_cases hq : p ∈ A ∪ Z
    · rw [indicator_of_mem hq]
      exact Set.indicator_le (fun _ _ => le_rfl) _
    · rw [indicator_of_notMem hq]
      refine le_of_eq (indicator_of_notMem (fun hpK => hq ?_) _)
      obtain ⟨q, hq', hqp⟩ := hpK
      have hpsec : p ∈ nConeSector (n - 2) ℓ := by
        by_contra hns
        exact hq (Or.inr hns)
      have he := S.cone_injOn (show (γ q.1, q.2.1, q.2.2) ∈ {x : S.Link × ℝ × _ | 0 < x.2.1}
        from hboxpos hq') (show (γ p.1, p.2.1, p.2.2) ∈ {x : S.Link × ℝ × _ | 0 < x.2.1}
        from hpsec.1) hqp
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, hr, hu⟩ := he
      have hqr := hq'.2.1
      have hqu : ‖q.2.2‖ ≤ R := mem_closedBall_zero_iff.1 hq'.2.2
      refine Or.inl ⟨mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2
        ⟨?_, ?_⟩⟩), ?_⟩
      · rw [Real.norm_eq_abs, abs_of_nonneg hpsec.2.1]
        exact hpsec.2.2.le.trans (le_max_left _ _)
      · rw [Real.norm_eq_abs, abs_of_pos hpsec.1, ← hr]
        exact (hqr.2.trans hb1).trans ((le_max_left _ _).trans (le_max_right _ _))
      · rw [← hu]
        exact hqu.trans ((le_max_right _ _).trans (le_max_right _ _))
      · change p.2.1 ≤ b0
        rw [← hr]
        exact hqr.2.trans hbb0
  have hKν : (riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
      (fun x => ENNReal.ofReal (heatNormalizationGen n S.age * Real.exp (-S.potential x))) K
        < c := by
    have h1 := hMeas (K.indicator 1) (measurable_one.indicator hKm)
    calc _ = ∫⁻ x in nConeSectorMap S γ '' nConeSector (n - 2) ℓ, K.indicator 1 x
          ∂((riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
            fun x => ENNReal.ofReal (heatNormalizationGen n S.age * Real.exp (-S.potential x)))
          := by
          rw [lintegral_indicator_one hKm, Measure.restrict_apply hKm, inter_eq_left.2 hKsec]
      _ = ∫⁻ p, K.indicator 1 (nConeSectorMap S γ p) ∂ν := h1.symm
      _ ≤ ∫⁻ p, (A ∪ Z).indicator 1 p ∂ν := lintegral_mono hpt
      _ = ν (A ∪ Z) := lintegral_indicator_one (hAm.union hZm)
      _ ≤ ν A + ν Z := measure_union_le _ _
      _ = ν A := by rw [hZ0, add_zero]
      _ ≤ c / 2 := hb0ν
      _ < c := ENNReal.half_lt_self hc0.ne' hctop
  -- the row masses
  have hev := eventually_measure_lt_of_tests _
    (fun i => Measure.map Subtype.val
      ((conjugateKernelMeasure (X (S.subsequence i)).data.S.base.metric
        (X (S.subsequence i)).kernel (X (S.subsequence i)).time
        (X (S.subsequence i)).data.basepoint (t (S.subsequence i))).comap
          ((S.domain i).domRestrict (S.chart i))))
    (fun h h0 h1 => S.tests h h0 h1) hK₀ hK₀pos hKc hKν
  have hsm : MeasurableSet (Metric.closedBall (0 : NSplitConeModel (n - 2)) R ∩
      {p | p.2.1 ≤ b}) :=
    Metric.isClosed_closedBall.measurableSet.inter
      (measurableSet_le measurable_snd.fst measurable_const)
  filter_upwards [hev] with i hi
  refine le_trans ?_ (hi.le.trans (min_le_left _ _))
  rw [nSectorRowMeasure_apply S hγ a i hsm, Measure.map_apply measurable_subtype_coe hKm,
    (S.chart_embedding i).comap_apply]
  refine measure_mono ?_
  rintro _ ⟨p, ⟨⟨hpR, hpb⟩, hpT⟩, rfl⟩
  have hpK : nConeSectorMap S γ p ∈ K := by
    refine ⟨p, ⟨⟨hpT.1.2.1, hpT.1.2.2.le⟩, ⟨hpT.2.le, hpb⟩, ?_⟩, rfl⟩
    exact mem_closedBall_zero_iff.2 ((norm_snd_le p.2).trans ((norm_snd_le p).trans
      (mem_closedBall_zero_iff.1 hpR)))
  exact ⟨⟨nConeSectorMap S γ p, hpT.1.1.2⟩, hpK, rfl⟩

end RicciFlow.Bamler.Structure
