/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NConeSectorRowVertexProof

/-! # The tests on a fixed truncation of the cone sector, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5777), and the `𝔽`-convergence in the proof of `Prop_eps_reg_codim_4_weaker`
(line 7316).

Proved here:

* `tendsto_lintegral_of_tests` (generic): test convergence gives convergence of the
  lintegrals of the tests, once the limit charges a compact set;
* `arcLength_image_isOpen`: an arc-length circle maps open subsets of `(0, ℓ)` to open
  subsets of the link (its range is an open connected component, and the complement of the
  image in the range is the compact image of the rest of `[0, ℓ]`);
* `nConeSectorMap_image_mem_nhds`: the cone sector map is open at points of the open sector
  `θ ∈ (0, ℓ)`, `r > 0`. The radius and the `ℝ^k` coordinate are read off continuously on the
  limit from the potential and the splitting coordinates (`cone_potential`,
  `cone_coordinate`), and the link coordinate from injectivity and compactness of the link;
* the transport `G = g ∘ Φ⁻¹` of a test `g` supported in the open truncated sector is a
  continuous compactly supported function on the limit;
* `nConeSectorFixedTruncationGen_proved`: the frozen `NConeSectorFixedTruncationStatementGen E n`.
  A test `h` is split as `h χ + h (1 - χ)` with an explicit cutoff `χ` supported in the open
  truncated sector; `h χ` is handled by `S.tests` through the transport, and `h (1 - χ)` is
  supported in a set near the `θ`-cut and near `r = b` whose cone mass and whose limit row
  masses (by `eventually_measure_lt_of_tests`) are small;
* `nConeSectorTruncationGen_proved`: the frozen `NConeSectorTruncationStatementGen E n`, by the
  glue `nConeSectorTruncationGen_of_children`.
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

/-! ## Lintegrals of tests -/

/-- **Lintegral convergence from test convergence.** If measures `μ i` converge to `ν`, finite
on compacts, on compactly supported continuous tests with values in `[0, 1]`, and `ν` charges a
compact set, then the lintegrals of such tests converge. -/
theorem tendsto_lintegral_of_tests {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν] (μ : ℕ → Measure X)
    (htests : ∀ h : CompactlySupportedContinuousMap X ℝ, 0 ≤ h → (∀ x, h x ≤ 1) →
      Tendsto (fun i => ∫ x, h x ∂μ i) atTop (𝓝 (∫ x, h x ∂ν)))
    {K₀ : Set X} (hK₀ : IsCompact K₀) (hK₀pos : 0 < ν K₀)
    (h : CompactlySupportedContinuousMap X ℝ) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (h x) ∂μ i) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (h x) ∂ν)) := by
  obtain ⟨ψ, hψK, -, hψc, hψ01⟩ := exists_continuous_one_zero_of_isCompact
    (h.hasCompactSupport.isCompact.union hK₀) isClosed_empty (disjoint_empty _)
  let Ψ : CompactlySupportedContinuousMap X ℝ := ⟨ψ, hψc⟩
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x => (hψ01 x).1
  have hΨ1 : ∀ x, Ψ x ≤ 1 := fun x => (hψ01 x).2
  have hconv : ∀ (g : CompactlySupportedContinuousMap X ℝ), (∀ x, 0 ≤ g x) →
      ∀ m : Measure X, ∫ x, g x ∂m = (∫⁻ x, ENNReal.ofReal (g x) ∂m).toReal :=
    fun g hpos m =>
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpos) g.continuous.aestronglyMeasurable
  have hpos : ∀ g : CompactlySupportedContinuousMap X ℝ, (∀ x, 0 ≤ g x) → 0 ≤ g :=
    fun g hg => CompactlySupportedContinuousMap.le_def.2 fun x => by simpa using hg x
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
  have hhψ : ∀ x, h x ≤ Ψ x := by
    intro x
    by_cases hx : x ∈ tsupport h
    · rw [show Ψ x = 1 from hψK (Or.inl hx)]
      exact h1 x
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact hΨ0 x
  have hev : ∀ᶠ i in atTop, ∫⁻ x, ENNReal.ofReal (h x) ∂μ i ≠ ⊤ :=
    hΨev.mono fun i hi => ne_top_of_le_ne_top hi
      (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hhψ x))
  have hν_top : ∫⁻ x, ENNReal.ofReal (h x) ∂ν ≠ ⊤ :=
    ((lintegral_ofReal_le_measure_tsupport ν h1).trans_lt
      h.hasCompactSupport.isCompact.measure_lt_top).ne
  have hlim := ENNReal.tendsto_ofReal (htests h (hpos h h0) h1)
  rw [hconv h h0 ν, ENNReal.ofReal_toReal hν_top] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with i hi
  rw [hconv h h0, ENNReal.ofReal_toReal hi]

/-! ## Openness of the cone sector map -/

/-- An arc-length circle maps open subsets of `(0, ℓ)` to open subsets of the link. -/
theorem arcLength_image_isOpen {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N] [T2Space N]
    [SigmaCompactSpace N] {g : SmoothRiemannianMetric (𝓡 1) N} {ℓ : ℝ} {γ : ℝ → N}
    (hγ : IsArcLengthCircle g ℓ γ) {I : Set ℝ} (hI : IsOpen I) (hI0 : I ⊆ Ioo 0 ℓ) :
    IsOpen (γ '' I) := by
  have _ : LocallyConnectedSpace N :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) N
  have hR : IsOpen (range γ) := hγ.range_eq ▸ isOpen_connectedComponent
  have hc : IsClosed (γ '' (Icc 0 ℓ \ I)) :=
    ((isCompact_Icc.diff hI).image hγ.smooth.continuous).isClosed
  have hγℓ : γ ℓ = γ 0 := by simpa using hγ.periodic 0
  have heq : γ '' I = range γ ∩ (γ '' (Icc 0 ℓ \ I))ᶜ := by
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨mem_range_self θ, ?_⟩
      rintro ⟨θ', ⟨hθ'1, hθ'2⟩, he⟩
      have hθo := hI0 hθ
      rcases eq_or_lt_of_le hθ'1.2 with h | h
      · rw [h, hγℓ] at he
        have := hγ.injOn ⟨le_rfl, hγ.length_pos⟩ ⟨hθo.1.le, hθo.2⟩ he
        linarith [hθo.1]
      · have := hγ.injOn ⟨hθ'1.1, h⟩ ⟨hθo.1.le, hθo.2⟩ he
        exact hθ'2 (by rwa [this])
    · rintro ⟨⟨θ0, rfl⟩, hx⟩
      obtain ⟨θ', hθ', he⟩ := hγ.periodic.exists_mem_Ico₀ hγ.length_pos θ0
      refine ⟨θ', ?_, he.symm⟩
      by_contra hθI
      exact hx ⟨θ', ⟨Ico_subset_Icc_self hθ', hθI⟩, he.symm⟩
  rw [heq]
  exact hR.inter hc.isOpen_compl

section Open
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
  (S : SplitConeLimitGen n k 1 X y t)

/-- The splitting coordinates of the limit as a point of `ℝ^k`. -/
def limitCoordVec (x : S.Limit) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun a => S.coordinate a x

theorem limitCoordVec_continuous : Continuous (limitCoordVec S) :=
  (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k => ℝ)).comp
    (continuous_pi fun a => (S.coordinate_smooth a).continuous)

theorem limitCoordVec_cone {q : S.Link × ℝ × EuclideanSpace ℝ (Fin k)} (hq : 0 < q.2.1) :
    limitCoordVec S (S.cone q) = q.2.2 := by
  unfold limitCoordVec
  have : (fun a => S.coordinate a (S.cone q)) = q.2.2.ofLp :=
    funext fun a => S.cone_coordinate q hq a
  rw [this, WithLp.toLp_ofLp]

/-- The squared cone radius read on the limit from the potential and the coordinates. -/
def limitRadiusSq (x : S.Limit) : ℝ :=
  4 * S.age * (S.potential x - S.entropy) - ‖limitCoordVec S x‖ ^ 2

theorem limitRadiusSq_continuous : Continuous (limitRadiusSq S) :=
  (continuous_const.mul (S.potential_smooth.continuous.sub continuous_const)).sub
    ((limitCoordVec_continuous S).norm.pow 2)

theorem limitRadiusSq_cone {q : S.Link × ℝ × EuclideanSpace ℝ (Fin k)} (hq : 0 < q.2.1) :
    limitRadiusSq S (S.cone q) = q.2.1 ^ 2 := by
  unfold limitRadiusSq
  rw [S.cone_potential q hq, limitCoordVec_cone S hq, add_sub_cancel_left]
  have := S.age_pos
  have h4 : 4 * S.age * ((q.2.1 ^ 2 + ‖q.2.2‖ ^ 2) / (4 * S.age)) =
      q.2.1 ^ 2 + ‖q.2.2‖ ^ 2 := by
    field_simp
  rw [h4]
  ring

variable {ℓ : ℝ} {γ : ℝ → S.Link}

/-- **The cone sector map is open on the open sector.** -/
theorem nConeSectorMap_image_mem_nhds (hγ : IsArcLengthCircle S.linkMetric ℓ γ)
    {p : NSplitConeModel k} (hp1 : p.1 ∈ Ioo 0 ℓ) (hp2 : 0 < p.2.1)
    {N : Set (NSplitConeModel k)} (hN : N ∈ 𝓝 p) :
    nConeSectorMap S γ '' N ∈ 𝓝 (nConeSectorMap S γ p) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  set δ := min ε (min (p.1 / 2) (min ((ℓ - p.1) / 2) (p.2.1 / 2))) with hδ
  have hδ0 : 0 < δ := lt_min hε (lt_min (by linarith [hp1.1])
    (lt_min (by linarith [hp1.2]) (by linarith)))
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ p.1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (ℓ - p.1) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : δ ≤ p.2.1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set I := Ioo (p.1 - δ) (p.1 + δ) with hIdef
  have hI0 : I ⊆ Ioo 0 ℓ := fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hIo : IsOpen (γ '' I) := arcLength_image_isOpen hγ isOpen_Ioo hI0
  set B : Set (S.Link × ℝ × EuclideanSpace ℝ (Fin k)) :=
    (γ '' I)ᶜ ×ˢ (Icc (p.2.1 - δ) (p.2.1 + δ) ×ˢ Metric.closedBall p.2.2 δ) with hBdef
  have hBpos : B ⊆ {q : S.Link × ℝ × EuclideanSpace ℝ (Fin k) | 0 < q.2.1} := by
    intro q hq
    have := hq.2.1.1
    change 0 < q.2.1
    linarith
  set D := S.cone '' B with hDdef
  have hBc : IsCompact B :=
    hIo.isClosed_compl.isCompact.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hDc : IsClosed D :=
    (hBc.image_of_continuousOn (S.cone_continuousOn.mono hBpos)).isClosed
  set V := (S.cone '' {q | 0 < q.2.1}) ∩
    (limitRadiusSq S ⁻¹' Ioo ((p.2.1 - δ) ^ 2) ((p.2.1 + δ) ^ 2)) ∩
    (limitCoordVec S ⁻¹' Metric.ball p.2.2 δ) ∩ Dᶜ with hVdef
  have hVo : IsOpen V :=
    ((S.cone_isOpen.inter (isOpen_Ioo.preimage (limitRadiusSq_continuous S))).inter
      (Metric.isOpen_ball.preimage (limitCoordVec_continuous S))).inter hDc.isOpen_compl
  have hp2' : (γ p.1, p.2.1, p.2.2) ∈
      {q : S.Link × ℝ × EuclideanSpace ℝ (Fin k) | 0 < q.2.1} := hp2
  have hpV : nConeSectorMap S γ p ∈ V := by
    rw [hVdef]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact ⟨(γ p.1, p.2.1, p.2.2), hp2', rfl⟩
    · change limitRadiusSq S (S.cone (γ p.1, p.2.1, p.2.2)) ∈
        Ioo ((p.2.1 - δ) ^ 2) ((p.2.1 + δ) ^ 2)
      rw [limitRadiusSq_cone S hp2']
      constructor <;> nlinarith
    · change limitCoordVec S (S.cone (γ p.1, p.2.1, p.2.2)) ∈ Metric.ball p.2.2 δ
      rw [limitCoordVec_cone S hp2']
      exact Metric.mem_ball_self hδ0
    · rintro ⟨q, hq, he⟩
      have := S.cone_injOn (hBpos hq) hp2' he
      rw [this] at hq
      exact hq.1 ⟨p.1, ⟨by linarith, by linarith⟩, rfl⟩
  refine Filter.mem_of_superset (hVo.mem_nhds hpV) ?_
  rintro x ⟨⟨⟨⟨q, hq, rfl⟩, hr⟩, hu⟩, hD⟩
  have hq' : 0 < q.2.1 := hq
  simp only [mem_preimage, limitRadiusSq_cone S hq', limitCoordVec_cone S hq', mem_Ioo]
    at hr hu
  have hr1 : p.2.1 - δ < q.2.1 := lt_of_pow_lt_pow_left₀ 2 hq'.le hr.1
  have hr2 : q.2.1 < p.2.1 + δ := lt_of_pow_lt_pow_left₀ 2 (by linarith) hr.2
  have hqI : q.1 ∈ γ '' I := by
    by_contra hn
    exact hD ⟨q, ⟨hn, ⟨hr1.le, hr2.le⟩, Metric.mem_closedBall.2 (Metric.mem_ball.1 hu).le⟩,
      rfl⟩
  obtain ⟨θ, hθ, hθq⟩ := hqI
  refine ⟨(θ, q.2.1, q.2.2), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · rw [Real.dist_eq]
      exact abs_sub_lt_iff.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    · rw [Real.dist_eq]
      exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    · exact (Metric.mem_ball.1 hu).trans_le hδε
  · change S.cone (γ θ, q.2.1, q.2.2) = S.cone q
    rw [hθq]

end Open

/-! ## The transport of tests to the limit -/

/-- The open truncated sector `θ ∈ (0, ℓ)`, `r > b`. -/
def nOpenSector (k : ℕ) (ℓ b : ℝ) : Set (NSplitConeModel k) :=
  {p | p.1 ∈ Ioo 0 ℓ ∧ b < p.2.1}

theorem nOpenSector_isOpen (k : ℕ) (ℓ b : ℝ) : IsOpen (nOpenSector k ℓ b) :=
  (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt continuous_const
    (continuous_snd.fst : Continuous fun p : NSplitConeModel k => p.2.1))

theorem nOpenSector_subset {k : ℕ} {ℓ b : ℝ} (hb : 0 ≤ b) :
    nOpenSector k ℓ b ⊆ nConeSector k ℓ :=
  fun _ hp => ⟨hb.trans_lt hp.2, hp.1.1.le, hp.1.2⟩

section Transport
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
  (S : SplitConeLimitGen n k 1 X y t) {ℓ b : ℝ} {γ : ℝ → S.Link}

/-- The transport `g ∘ Φ⁻¹` of a function on the open truncated sector, extended by zero. -/
def nSectorTransport (γ : ℝ → S.Link) (ℓ b : ℝ) (g : NSplitConeModel k → ℝ) : S.Limit → ℝ :=
  (nConeSectorMap S γ '' nOpenSector k ℓ b).indicator
    (g ∘ Function.invFunOn (nConeSectorMap S γ) (nOpenSector k ℓ b))

theorem nConeSectorMap_openSector_isOpen (hγ : IsArcLengthCircle S.linkMetric ℓ γ)
    (hb : 0 ≤ b) : IsOpen (nConeSectorMap S γ '' nOpenSector k ℓ b) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  exact nConeSectorMap_image_mem_nhds S hγ hp.1 (hb.trans_lt hp.2)
    ((nOpenSector_isOpen k ℓ b).mem_nhds hp)

theorem nConeSectorMap_openSector_injOn (hγ : IsArcLengthCircle S.linkMetric ℓ γ)
    (hb : 0 ≤ b) : InjOn (nConeSectorMap S γ) (nOpenSector k ℓ b) :=
  (nConeSectorMap_injOn S hγ).mono (nOpenSector_subset hb)

theorem nConeSectorMap_invFunOn_continuousAt (hγ : IsArcLengthCircle S.linkMetric ℓ γ)
    (hb : 0 ≤ b) {p : NSplitConeModel k} (hp : p ∈ nOpenSector k ℓ b) :
    ContinuousAt (Function.invFunOn (nConeSectorMap S γ) (nOpenSector k ℓ b))
      (nConeSectorMap S γ p) := by
  have hleft := (nConeSectorMap_openSector_injOn S hγ hb).leftInvOn_invFunOn
  unfold ContinuousAt
  refine Filter.tendsto_def.2 fun N hN => ?_
  rw [hleft hp] at hN
  refine Filter.mem_of_superset (nConeSectorMap_image_mem_nhds S hγ hp.1 (hb.trans_lt hp.2)
    (inter_mem hN ((nOpenSector_isOpen k ℓ b).mem_nhds hp))) ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [mem_preimage, hleft hq.2]
  exact hq.1

theorem nConeSectorMap_invFunOn_continuousOn (hγ : IsArcLengthCircle S.linkMetric ℓ γ)
    (hb : 0 ≤ b) : ContinuousOn (Function.invFunOn (nConeSectorMap S γ) (nOpenSector k ℓ b))
      (nConeSectorMap S γ '' nOpenSector k ℓ b) := by
  rintro _ ⟨p, hp, rfl⟩
  exact (nConeSectorMap_invFunOn_continuousAt S hγ hb hp).continuousWithinAt

theorem nSectorTransport_apply (hγ : IsArcLengthCircle S.linkMetric ℓ γ) (hb : 0 ≤ b)
    {g : NSplitConeModel k → ℝ} (hgO : tsupport g ⊆ nOpenSector k ℓ b)
    {p : NSplitConeModel k} (hp : p ∈ nConeSector k ℓ) :
    nSectorTransport S γ ℓ b g (nConeSectorMap S γ p) = g p := by
  have hinj := nConeSectorMap_injOn S hγ (k := k)
  by_cases hpO : p ∈ nOpenSector k ℓ b
  · rw [nSectorTransport, indicator_of_mem (mem_image_of_mem _ hpO)]
    exact congrArg g ((nConeSectorMap_openSector_injOn S hγ hb).leftInvOn_invFunOn hpO)
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hpO (hgO h)), nSectorTransport,
      indicator_of_notMem]
    rintro ⟨q, hq, he⟩
    have := hinj (nOpenSector_subset hb hq) hp he
    exact hpO (this ▸ hq)

theorem nSectorTransport_eq_zero (hγ : IsArcLengthCircle S.linkMetric ℓ γ) (hb : 0 ≤ b)
    {g : NSplitConeModel k → ℝ} (hgO : tsupport g ⊆ nOpenSector k ℓ b) {x : S.Limit}
    (hx : x ∉ nConeSectorMap S γ '' tsupport g) : nSectorTransport S γ ℓ b g x = 0 := by
  by_cases hxO : x ∈ nConeSectorMap S γ '' nOpenSector k ℓ b
  · obtain ⟨q, hq, rfl⟩ := hxO
    rw [nSectorTransport_apply S hγ hb hgO (nOpenSector_subset hb hq)]
    exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨q, h, rfl⟩
  · rw [nSectorTransport, indicator_of_notMem hxO]

theorem nSectorTransport_image_isCompact (hγ : IsArcLengthCircle S.linkMetric ℓ γ)
    (hb : 0 ≤ b) {g : NSplitConeModel k → ℝ} (hgc : HasCompactSupport g)
    (hgO : tsupport g ⊆ nOpenSector k ℓ b) : IsCompact (nConeSectorMap S γ '' tsupport g) :=
  hgc.isCompact.image_of_continuousOn
    ((nConeSectorMap_continuousOn S hγ).mono fun _ hp => hb.trans_lt (hgO hp).2)

theorem nSectorTransport_continuous (hγ : IsArcLengthCircle S.linkMetric ℓ γ) (hb : 0 ≤ b)
    {g : NSplitConeModel k → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgO : tsupport g ⊆ nOpenSector k ℓ b) : Continuous (nSectorTransport S γ ℓ b g) := by
  have hKc := nSectorTransport_image_isCompact S hγ hb hgc hgO
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ nConeSectorMap S γ '' tsupport g
  · obtain ⟨p, hp, rfl⟩ := hx
    have hpO := hgO hp
    have hev : nSectorTransport S γ ℓ b g =ᶠ[𝓝 (nConeSectorMap S γ p)]
        g ∘ Function.invFunOn (nConeSectorMap S γ) (nOpenSector k ℓ b) := by
      filter_upwards [(nConeSectorMap_openSector_isOpen S hγ hb).mem_nhds
        (mem_image_of_mem _ hpO)] with z hz
      rw [nSectorTransport, indicator_of_mem hz]
    exact (hg.continuousAt.comp (nConeSectorMap_invFunOn_continuousAt S hγ hb hpO)).congr
      hev.symm
  · have hev : nSectorTransport S γ ℓ b g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hx] with z hz
      exact nSectorTransport_eq_zero S hγ hb hgO hz
    exact continuousAt_const.congr hev.symm

theorem nSectorTransport_hasCompactSupport (hγ : IsArcLengthCircle S.linkMetric ℓ γ)
    (hb : 0 ≤ b) {g : NSplitConeModel k → ℝ} (hgc : HasCompactSupport g)
    (hgO : tsupport g ⊆ nOpenSector k ℓ b) : HasCompactSupport (nSectorTransport S γ ℓ b g) :=
  HasCompactSupport.intro (nSectorTransport_image_isCompact S hγ hb hgc hgO)
    fun _ hx => nSectorTransport_eq_zero S hγ hb hgO hx

theorem nSectorTransport_nonneg {g : NSplitConeModel k → ℝ} (h0 : ∀ p, 0 ≤ g p)
    (x : S.Limit) : 0 ≤ nSectorTransport S γ ℓ b g x :=
  Set.indicator_nonneg (fun _ _ => h0 _) x

theorem nSectorTransport_le_one {g : NSplitConeModel k → ℝ} (h1 : ∀ p, g p ≤ 1)
    (x : S.Limit) : nSectorTransport S γ ℓ b g x ≤ 1 := by
  unfold nSectorTransport Set.indicator
  split_ifs
  exacts [h1 _, zero_le_one]

end Transport

/-! ## Row measures and the limit measure through the cone sector map -/

/-- The cone measure does not charge the complement of the fundamental sector. -/
theorem nSplitConeMeasure_compl_sector (k : ℕ) (ℓ W τ : ℝ) :
    nSplitConeMeasure k ℓ W τ (nConeSector k ℓ)ᶜ = 0 := by
  have hsecm : MeasurableSet (nConeSector k ℓ) :=
    (measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurable_fst measurableSet_Ico)
  rw [nSplitConeMeasure, withDensity_apply _ hsecm.compl,
    setLIntegral_congr_fun hsecm.compl (g := fun _ => 0) fun p hp => ?_, lintegral_zero]
  simp only [nConeSector, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, not_and_or] at hp
  rcases hp with hr | hθ
  · simp only [nSplitConeDensity, max_eq_right (not_lt.mp hr), mul_zero, ENNReal.ofReal_zero]
  · simp only [nSplitConeDensity, indicator_of_notMem hθ, zero_mul, ENNReal.ofReal_zero]

section Rows
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
  (S : SplitConeLimitGen n k 1 X y t) {ℓ b : ℝ} {γ : ℝ → S.Link}

/-- A truncated row mass is at most the limit row mass of a closed set containing the image. -/
theorem nSectorRowMeasure_le_of_mapsTo (hγ : IsArcLengthCircle S.linkMetric ℓ γ) (a : ℝ)
    (i : ℕ) {s : Set (NSplitConeModel k)} (hs : MeasurableSet s) {K : Set S.Limit}
    (hK : IsClosed K)
    (hsK : ∀ p ∈ s ∩ nSectorTrunc S γ ℓ a i, nConeSectorMap S γ p ∈ K) :
    letI : MeasurableSpace S.Limit := borel S.Limit
    nSectorRowMeasure S γ ℓ a i s ≤ Measure.map Subtype.val
      ((conjugateKernelMeasure (X (S.subsequence i)).data.S.base.metric
        (X (S.subsequence i)).kernel (X (S.subsequence i)).time
        (X (S.subsequence i)).data.basepoint (t (S.subsequence i))).comap
          ((S.domain i).domRestrict (S.chart i))) K := by
  let _ : MeasurableSpace S.Limit := borel S.Limit
  have _ : BorelSpace S.Limit := ⟨rfl⟩
  rw [nSectorRowMeasure_apply S hγ a i hs, Measure.map_apply measurable_subtype_coe
    hK.measurableSet, (S.chart_embedding i).comap_apply]
  refine measure_mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨⟨nConeSectorMap S γ p, hp.2.1.1.2⟩, hsK p hp, rfl⟩

/-- On the open truncated sector, the truncated row measure is the limit row measure read
through `Φ⁻¹`. -/
theorem nSectorRowMeasure_restrict_openSector (hγ : IsArcLengthCircle S.linkMetric ℓ γ)
    (hb : 0 ≤ b) (i : ℕ) :
    letI : MeasurableSpace S.Limit := borel S.Limit
    (nSectorRowMeasure S γ ℓ b i).restrict (nOpenSector k ℓ b) =
      Measure.map (Function.invFunOn (nConeSectorMap S γ) (nOpenSector k ℓ b))
        ((Measure.map Subtype.val
          ((conjugateKernelMeasure (X (S.subsequence i)).data.S.base.metric
            (X (S.subsequence i)).kernel (X (S.subsequence i)).time
            (X (S.subsequence i)).data.basepoint (t (S.subsequence i))).comap
              ((S.domain i).domRestrict (S.chart i)))).restrict
          (nConeSectorMap S γ '' nOpenSector k ℓ b)) := by
  let _ : MeasurableSpace S.Limit := borel S.Limit
  have _ : BorelSpace S.Limit := ⟨rfl⟩
  have hOm : MeasurableSet (nOpenSector k ℓ b) := (nOpenSector_isOpen k ℓ b).measurableSet
  have hPm : MeasurableSet (nConeSectorMap S γ '' nOpenSector k ℓ b) :=
    (nConeSectorMap_openSector_isOpen S hγ hb).measurableSet
  have hleft := (nConeSectorMap_openSector_injOn S hγ hb).leftInvOn_invFunOn
  have hΨae := (nConeSectorMap_invFunOn_continuousOn S hγ hb).aemeasurable hPm
    (μ := Measure.map Subtype.val
      ((conjugateKernelMeasure (X (S.subsequence i)).data.S.base.metric
        (X (S.subsequence i)).kernel (X (S.subsequence i)).time
        (X (S.subsequence i)).data.basepoint (t (S.subsequence i))).comap
          ((S.domain i).domRestrict (S.chart i))))
  ext s hs
  rw [Measure.restrict_apply hs, nSectorRowMeasure_apply S hγ b i (hs.inter hOm),
    Measure.map_apply_of_aemeasurable hΨae hs, Measure.restrict_apply' hPm]
  have hset : Function.invFunOn (nConeSectorMap S γ) (nOpenSector k ℓ b) ⁻¹' s ∩
      nConeSectorMap S γ '' nOpenSector k ℓ b = nConeSectorMap S γ '' (s ∩ nOpenSector k ℓ b) := by
    ext x
    constructor
    · rintro ⟨hx, ⟨q, hq, rfl⟩⟩
      refine ⟨q, ⟨?_, hq⟩, rfl⟩
      rw [mem_preimage, hleft hq] at hx
      exact hx
    · rintro ⟨q, ⟨hqs, hq⟩, rfl⟩
      refine ⟨?_, q, hq, rfl⟩
      rw [mem_preimage, hleft hq]
      exact hqs
  have hImg : MeasurableSet (nConeSectorMap S γ '' (s ∩ nOpenSector k ℓ b)) :=
    (hs.inter hOm).image_of_continuousOn_injOn
      ((nConeSectorMap_continuousOn S hγ).mono fun _ hp => hb.trans_lt hp.2.2)
      ((nConeSectorMap_injOn S hγ).mono fun _ hp => nOpenSector_subset hb hp.2)
  rw [hset, Measure.map_apply measurable_subtype_coe hImg, (S.chart_embedding i).comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨p, ⟨⟨hps, hpO⟩, hpT⟩, rfl⟩
    exact ⟨⟨nConeSectorMap S γ p, hpT.1.1.2⟩, ⟨p, ⟨hps, hpO⟩, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨p, ⟨hps, hpO⟩, hpw⟩, rfl⟩
    have hpD : nConeSectorMap S γ p ∈ S.domain i := by
      rw [hpw]
      exact w.2
    refine ⟨p, ⟨⟨hps, hpO⟩, ⟨⟨⟨hb.trans_lt hpO.2, hpD⟩, hpO.1.1.le, hpO.1.2⟩, hpO.2⟩⟩, ?_⟩
    change S.chart i (nConeSectorMap S γ p) = S.chart i w.1
    rw [hpw]

/-- Lintegrals against the truncated row measure of tests supported in the open truncated
sector are lintegrals of their transports against the limit row measure. -/
theorem lintegral_nSectorRowMeasure_eq (hγ : IsArcLengthCircle S.linkMetric ℓ γ)
    (hb : 0 ≤ b) (i : ℕ) {g : NSplitConeModel k → ℝ} (hg : Continuous g)
    (hgO : tsupport g ⊆ nOpenSector k ℓ b) :
    letI : MeasurableSpace S.Limit := borel S.Limit
    ∫⁻ p, ENNReal.ofReal (g p) ∂nSectorRowMeasure S γ ℓ b i =
      ∫⁻ x, ENNReal.ofReal (nSectorTransport S γ ℓ b g x) ∂(Measure.map Subtype.val
        ((conjugateKernelMeasure (X (S.subsequence i)).data.S.base.metric
          (X (S.subsequence i)).kernel (X (S.subsequence i)).time
          (X (S.subsequence i)).data.basepoint (t (S.subsequence i))).comap
            ((S.domain i).domRestrict (S.chart i)))) := by
  let _ : MeasurableSpace S.Limit := borel S.Limit
  have _ : BorelSpace S.Limit := ⟨rfl⟩
  have hPm : MeasurableSet (nConeSectorMap S γ '' nOpenSector k ℓ b) :=
    (nConeSectorMap_openSector_isOpen S hγ hb).measurableSet
  have hsuppO : (fun p => ENNReal.ofReal (g p)).support ⊆ nOpenSector k ℓ b := by
    intro p hp
    refine hgO (subset_tsupport _ fun h0 => hp ?_)
    simp only [h0, ENNReal.ofReal_zero]
  have hGsupp : (fun x => ENNReal.ofReal (nSectorTransport S γ ℓ b g x)).support ⊆
      nConeSectorMap S γ '' nOpenSector k ℓ b := by
    intro x hx
    by_contra hn
    apply hx
    simp only [nSectorTransport, indicator_of_notMem hn, ENNReal.ofReal_zero]
  have hΨae := (nConeSectorMap_invFunOn_continuousOn S hγ hb).aemeasurable hPm
    (μ := Measure.map Subtype.val
      ((conjugateKernelMeasure (X (S.subsequence i)).data.S.base.metric
        (X (S.subsequence i)).kernel (X (S.subsequence i)).time
        (X (S.subsequence i)).data.basepoint (t (S.subsequence i))).comap
          ((S.domain i).domRestrict (S.chart i))))
  refine (setLIntegral_eq_of_support_subset hsuppO).symm.trans ?_
  rw [nSectorRowMeasure_restrict_openSector S hγ hb i,
    lintegral_map' hg.measurable.ennreal_ofReal.aemeasurable hΨae]
  refine Eq.trans ?_ (setLIntegral_eq_of_support_subset hGsupp)
  refine setLIntegral_congr_fun hPm fun x hx => ?_
  simp only [nSectorTransport, indicator_of_mem hx, Function.comp_apply]

end Rows

section Limit
variable {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
  (S : SplitConeLimitGen n (n - 2) 1 X y t) {ℓ : ℝ} {γ : ℝ → S.Link}

/-- **The limit mass of the image of a compact piece of the closed sector** is at most its
cone measure (the measure identity and the injectivity of the cone map). -/
theorem limitGaussian_image_le (hγ : IsArcLengthCircle S.linkMetric ℓ γ)
    (hMeas : letI : MeasurableSpace S.Limit := borel S.Limit
      ∀ f : S.Limit → ℝ≥0∞, Measurable f →
        ∫⁻ p, f (nConeSectorMap S γ p) ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age =
          ∫⁻ x in nConeSectorMap S γ '' nConeSector (n - 2) ℓ, f x
            ∂((riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
              fun x => ENNReal.ofReal
                (heatNormalizationGen n S.age * Real.exp (-S.potential x))))
    {Q : Set (NSplitConeModel (n - 2))} (hQc : IsCompact Q)
    (hQ : ∀ q ∈ Q, q.1 ∈ Icc 0 ℓ ∧ 0 < q.2.1) (hQ0 : ∀ q ∈ Q, q.1 = ℓ → ((0 : ℝ), q.2) ∈ Q) :
    letI : MeasurableSpace S.Limit := borel S.Limit
    (riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
      (fun x => ENNReal.ofReal (heatNormalizationGen n S.age * Real.exp (-S.potential x)))
        (nConeSectorMap S γ '' Q) ≤ nSplitConeMeasure (n - 2) ℓ S.entropy S.age Q := by
  let _ : MeasurableSpace S.Limit := borel S.Limit
  have _ : BorelSpace S.Limit := ⟨rfl⟩
  set ν := nSplitConeMeasure (n - 2) ℓ S.entropy S.age with hνdef
  have hKc : IsCompact (nConeSectorMap S γ '' Q) :=
    hQc.image_of_continuousOn ((nConeSectorMap_continuousOn S hγ).mono fun q hq => (hQ q hq).2)
  have hKm : MeasurableSet (nConeSectorMap S γ '' Q) := hKc.isClosed.measurableSet
  have hγℓ : γ ℓ = γ 0 := by simpa using hγ.periodic 0
  have hKsec : nConeSectorMap S γ '' Q ⊆ nConeSectorMap S γ '' nConeSector (n - 2) ℓ := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2⟩ := hQ q hq
    rcases eq_or_lt_of_le hq1.2 with h | h
    · refine ⟨(0, q.2), ⟨hq2, le_rfl, hγ.length_pos⟩, ?_⟩
      change S.cone (γ 0, q.2.1, q.2.2) = S.cone (γ q.1, q.2.1, q.2.2)
      rw [h, hγℓ]
    · exact ⟨q, ⟨hq2, hq1.1, h⟩, rfl⟩
  have hZm : MeasurableSet (nConeSector (n - 2) ℓ)ᶜ :=
    ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurable_fst measurableSet_Ico)).compl
  have hpt : ∀ p : NSplitConeModel (n - 2), (nConeSectorMap S γ '' Q).indicator 1
      (nConeSectorMap S γ p) ≤
        (Q ∪ (nConeSector (n - 2) ℓ)ᶜ).indicator (1 : NSplitConeModel (n - 2) → ℝ≥0∞) p := by
    intro p
    by_cases hp : p ∈ Q ∪ (nConeSector (n - 2) ℓ)ᶜ
    · rw [indicator_of_mem hp]
      exact Set.indicator_le (fun _ _ => le_rfl) _
    · rw [indicator_of_notMem hp]
      refine le_of_eq (indicator_of_notMem (fun hpK => hp ?_) _)
      obtain ⟨q, hq, hqp⟩ := hpK
      have hpsec : p ∈ nConeSector (n - 2) ℓ := by
        by_contra hns
        exact hp (Or.inr hns)
      obtain ⟨hq1, hq2⟩ := hQ q hq
      have he := S.cone_injOn (show (γ q.1, q.2.1, q.2.2) ∈ {x : S.Link × ℝ × _ | 0 < x.2.1}
        from hq2) (show (γ p.1, p.2.1, p.2.2) ∈ {x : S.Link × ℝ × _ | 0 < x.2.1}
        from hpsec.1) hqp
      simp only [Prod.mk.injEq] at he
      obtain ⟨hθ, hr, hu⟩ := he
      have hp2 : p.2 = q.2 := Prod.ext hr.symm hu.symm
      refine Or.inl ?_
      rcases eq_or_lt_of_le hq1.2 with h | h
      · rw [h, hγℓ] at hθ
        have h0 : p.1 = 0 := (hγ.injOn ⟨le_rfl, hγ.length_pos⟩ hpsec.2 hθ).symm
        have hpq : p = ((0 : ℝ), q.2) := Prod.ext h0 hp2
        rw [hpq]
        exact hQ0 q hq h
      · have h1 : p.1 = q.1 := (hγ.injOn ⟨hq1.1, h⟩ hpsec.2 hθ).symm
        have hpq : p = q := Prod.ext h1 hp2
        rw [hpq]
        exact hq
  have h1 := hMeas ((nConeSectorMap S γ '' Q).indicator 1) (measurable_one.indicator hKm)
  calc _ = ∫⁻ x in nConeSectorMap S γ '' nConeSector (n - 2) ℓ,
        (nConeSectorMap S γ '' Q).indicator 1 x
          ∂((riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
            fun x => ENNReal.ofReal (heatNormalizationGen n S.age * Real.exp (-S.potential x)))
          := by
        rw [lintegral_indicator_one hKm, Measure.restrict_apply hKm, inter_eq_left.2 hKsec]
    _ = ∫⁻ p, (nConeSectorMap S γ '' Q).indicator 1 (nConeSectorMap S γ p) ∂ν := h1.symm
    _ ≤ ∫⁻ p, (Q ∪ (nConeSector (n - 2) ℓ)ᶜ).indicator 1 p ∂ν := lintegral_mono hpt
    _ = ν (Q ∪ (nConeSector (n - 2) ℓ)ᶜ) :=
        lintegral_indicator_one (hQc.isClosed.measurableSet.union hZm)
    _ ≤ ν Q + ν (nConeSector (n - 2) ℓ)ᶜ := measure_union_le _ _
    _ = ν Q := by rw [hνdef, nSplitConeMeasure_compl_sector, add_zero]

/-- The cone integral of a test supported in the open truncated sector is the limit integral
of its transport. -/
theorem setLIntegral_openSector_eq (hγ : IsArcLengthCircle S.linkMetric ℓ γ)
    (hMeas : letI : MeasurableSpace S.Limit := borel S.Limit
      ∀ f : S.Limit → ℝ≥0∞, Measurable f →
        ∫⁻ p, f (nConeSectorMap S γ p) ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age =
          ∫⁻ x in nConeSectorMap S γ '' nConeSector (n - 2) ℓ, f x
            ∂((riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
              fun x => ENNReal.ofReal
                (heatNormalizationGen n S.age * Real.exp (-S.potential x))))
    {b : ℝ} (hb : 0 ≤ b) {g : NSplitConeModel (n - 2) → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgO : tsupport g ⊆ nOpenSector (n - 2) ℓ b) :
    letI : MeasurableSpace S.Limit := borel S.Limit
    ∫⁻ p in {p : NSplitConeModel (n - 2) | b < p.2.1}, ENNReal.ofReal (g p)
        ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age =
      ∫⁻ x, ENNReal.ofReal (nSectorTransport S γ ℓ b g x)
        ∂((riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
          fun x => ENNReal.ofReal (heatNormalizationGen n S.age * Real.exp (-S.potential x))) := by
  let _ : MeasurableSpace S.Limit := borel S.Limit
  have _ : BorelSpace S.Limit := ⟨rfl⟩
  have hGc := nSectorTransport_continuous S hγ hb hg hgc hgO
  have hsupp : (fun p => ENNReal.ofReal (g p)).support ⊆ {p | b < p.2.1} := by
    intro p hp
    refine (hgO (subset_tsupport _ fun h0 => hp ?_)).2
    simp only [h0, ENNReal.ofReal_zero]
  have hGsupp : (fun x => ENNReal.ofReal (nSectorTransport S γ ℓ b g x)).support ⊆
      nConeSectorMap S γ '' nConeSector (n - 2) ℓ := by
    intro x hx
    by_contra hn
    apply hx
    dsimp only
    rw [nSectorTransport_eq_zero S hγ hb hgO fun h' => hn
      (image_mono (fun _ hp => nOpenSector_subset hb (hgO hp)) h'), ENNReal.ofReal_zero]
  have hae : ∀ᵐ p ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age, p ∈ nConeSector (n - 2) ℓ := by
    rw [ae_iff]
    exact nSplitConeMeasure_compl_sector _ _ _ _
  rw [setLIntegral_eq_of_support_subset hsupp]
  calc ∫⁻ p, ENNReal.ofReal (g p) ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age =
        ∫⁻ p, ENNReal.ofReal (nSectorTransport S γ ℓ b g (nConeSectorMap S γ p))
          ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age :=
        lintegral_congr_ae (hae.mono fun p hp => by
          dsimp only
          rw [nSectorTransport_apply S hγ hb hgO hp])
    _ = _ := hMeas _ hGc.measurable.ennreal_ofReal
    _ = _ := setLIntegral_eq_of_support_subset hGsupp

end Limit

/-! ## The tests on a fixed truncation -/

theorem nSplitConeModel_volume_fst_eq (k : ℕ) (c : ℝ) :
    volume {p : NSplitConeModel k | p.1 = c} = 0 := by
  have : {p : NSplitConeModel k | p.1 = c} = {c} ×ˢ univ := by
    ext p
    simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem nSplitConeModel_volume_r_eq (k : ℕ) (c : ℝ) :
    volume {p : NSplitConeModel k | p.2.1 = c} = 0 := by
  have : {p : NSplitConeModel k | p.2.1 = c} = univ ×ˢ ({c} ×ˢ univ) := by
    ext p
    simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_singleton, zero_mul, mul_zero]

/-- **The tests on a fixed truncation, dimension `n`** (Bamler III,
`Thm_limit_from_almost_cone`, lines 5742–5777, and the `𝔽`-convergence at line 7316): the
frozen `NConeSectorFixedTruncationStatementGen E n`. -/
theorem nConeSectorFixedTruncationGen_proved (n : ℕ) :
    NConeSectorFixedTruncationStatementGen.{u} E n := by
  intro hn X y t S ℓ γ hγ hMeas b hb h h0 h1
  let _ : MeasurableSpace S.Limit := borel S.Limit
  have _ : BorelSpace S.Limit := ⟨rfl⟩
  have _ : LocallyCompactSpace S.Limit :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) S.Limit
  have _ : TopologicalSpace.MetrizableSpace S.Limit := Manifold.metrizableSpace (𝓡 n) S.Limit
  have _ := limitGaussian_isLocallyFiniteMeasure S
  obtain ⟨K₀, hK₀, hK₀pos⟩ := limitGaussian_exists_compact_pos S
  set ν := nSplitConeMeasure (n - 2) ℓ S.entropy S.age with hνdef
  have hpos : ∀ p, 0 ≤ h p := fun p => by
    simpa using CompactlySupportedContinuousMap.le_def.1 h0 p
  obtain ⟨R0, hR0⟩ := h.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ p, p ∉ Metric.closedBall (0 : NSplitConeModel (n - 2)) R0 → h p = 0 :=
    fun p hp => image_eq_zero_of_notMem_tsupport fun hp' => hp (hR0 hp')
  have hpr : ∀ p ∈ Metric.closedBall (0 : NSplitConeModel (n - 2)) R0,
      p.2.1 ≤ R0 ∧ ‖p.2.2‖ ≤ R0 := by
    intro p hp
    rw [mem_closedBall_zero_iff] at hp
    have h1' : ‖p.2.1‖ ≤ ‖p.2‖ := norm_fst_le p.2
    have h2' : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    have h3' : ‖p.2.2‖ ≤ ‖p.2‖ := norm_snd_le p.2
    rw [Real.norm_eq_abs] at h1'
    exact ⟨(le_abs_self _).trans (h1'.trans (h2'.trans hp)), h3'.trans (h2'.trans hp)⟩
  have hL : ∫⁻ p in {p : NSplitConeModel (n - 2) | b < p.2.1}, ENNReal.ofReal (h p) ∂ν ≠ ⊤ :=
    ne_top_of_le_ne_top (nSplitConeMeasure_closedBall_lt_top (k := n - 2) (ℓ := ℓ)
      (W := S.entropy) S.age_pos R0).ne
      ((setLIntegral_ofReal_le_measure ν hsupp h1 _).trans (measure_mono inter_subset_left))
  rw [ENNReal.tendsto_nhds hL]
  intro ε hε
  have hη : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- the sets near the `θ`-cut and near `r = b`
  set box : Set (NSplitConeModel (n - 2)) :=
    Icc 0 ℓ ×ˢ (Icc b R0 ×ˢ Metric.closedBall 0 R0) with hboxdef
  have hboxc : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  set Eδ : ℝ → Set (NSplitConeModel (n - 2)) := fun δ =>
    box ∩ {p | p.1 ≤ 2 * δ ∨ ℓ - 2 * δ ≤ p.1 ∨ p.2.1 ≤ b + 2 * δ} with hEδdef
  have hEc : ∀ δ, IsCompact (Eδ δ) := fun δ => hboxc.inter_right
    ((isClosed_le continuous_fst continuous_const).union
      ((isClosed_le continuous_const continuous_fst).union
        (isClosed_le continuous_snd.fst continuous_const)))
  have hEfin : ∀ δ, ν (Eδ δ) ≠ ⊤ := by
    intro δ
    refine ne_top_of_le_ne_top (nSplitConeMeasure_closedBall_lt_top (k := n - 2) (ℓ := ℓ)
      (W := S.entropy) S.age_pos (max ℓ R0)).ne (measure_mono fun p hp => ?_)
    obtain ⟨⟨hθ, hr, hu⟩, -⟩ := hp
    refine mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩)
    · rw [Real.norm_eq_abs, abs_of_nonneg hθ.1]
      exact hθ.2.trans (le_max_left _ _)
    · rw [Real.norm_eq_abs, abs_of_nonneg (hb.le.trans hr.1)]
      exact hr.2.trans (le_max_right _ _)
    · exact (mem_closedBall_zero_iff.1 hu).trans (le_max_right _ _)
  set δs : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hδsdef
  have hδs0 : ∀ m, 0 < δs m := fun m => Nat.one_div_pos_of_nat
  have hEanti : Antitone fun m => Eδ (δs m) := by
    intro m m' hmm' p hp
    have hδ : δs m' ≤ δs m := by
      have : (m : ℝ) + 1 ≤ (m' : ℝ) + 1 := by
        have := (Nat.cast_le (α := ℝ)).2 hmm'
        linarith
      exact one_div_le_one_div_of_le (by positivity) this
    refine ⟨hp.1, ?_⟩
    rcases hp.2 with h' | h' | h'
    · exact Or.inl (h'.trans (by linarith))
    · exact Or.inr (Or.inl (le_trans (by linarith) h'))
    · exact Or.inr (Or.inr (h'.trans (by linarith)))
  have hInter : ν (⋂ m, Eδ (δs m)) = 0 := by
    have hsub : (⋂ m, Eδ (δs m)) ⊆ {p : NSplitConeModel (n - 2) | p.1 = 0} ∪
        ({p | p.1 = ℓ} ∪ {p | p.2.1 = b}) := by
      intro p hp
      rw [mem_iInter] at hp
      obtain ⟨⟨hθ, hr, -⟩, -⟩ := hp 0
      by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or] at hn
      obtain ⟨hn1, hn2, hn3⟩ := hn
      have h1' : 0 < p.1 := lt_of_le_of_ne hθ.1 (Ne.symm hn1)
      have h2' : p.1 < ℓ := lt_of_le_of_ne hθ.2 hn2
      have h3' : b < p.2.1 := lt_of_le_of_ne hr.1 (Ne.symm hn3)
      have hc0 : 0 < min p.1 (min (ℓ - p.1) (p.2.1 - b)) :=
        lt_min h1' (lt_min (by linarith) (by linarith))
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hc0)
      have hm' : 2 * δs m < min p.1 (min (ℓ - p.1) (p.2.1 - b)) := by
        change 2 * (1 / ((m : ℝ) + 1)) < _
        linarith
      have hc1 : min p.1 (min (ℓ - p.1) (p.2.1 - b)) ≤ p.1 := min_le_left _ _
      have hc2 : min p.1 (min (ℓ - p.1) (p.2.1 - b)) ≤ ℓ - p.1 :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hc3 : min p.1 (min (ℓ - p.1) (p.2.1 - b)) ≤ p.2.1 - b :=
        (min_le_right _ _).trans (min_le_right _ _)
      rcases (hp m).2 with h' | h' | h' <;> linarith
    have hvol : ∀ A : Set (NSplitConeModel (n - 2)), volume A = 0 → ν A = 0 := by
      intro A hA
      rw [hνdef, nSplitConeMeasure]
      exact withDensity_absolutelyContinuous _ _ hA
    exact measure_mono_null hsub (measure_union_null (hvol _ (nSplitConeModel_volume_fst_eq _ _))
      (measure_union_null (hvol _ (nSplitConeModel_volume_fst_eq _ _))
        (hvol _ (nSplitConeModel_volume_r_eq _ _))))
  have hEtend := tendsto_measure_iInter_atTop (μ := ν) (s := fun m => Eδ (δs m))
    (fun m => (hEc _).isClosed.measurableSet.nullMeasurableSet) hEanti ⟨0, hEfin _⟩
  rw [hInter] at hEtend
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hEtend).2 (ε / 2) hη).exists
  set δ := δs m with hδdef
  have hδ : 0 < δ := hδs0 m
  have hmδ : ν (Eδ δ) < ε / 2 := hm
  -- the cutoff
  obtain ⟨χ, hχdef⟩ : ∃ χ : NSplitConeModel (n - 2) → ℝ, χ = fun p =>
      max 0 (min 1 (min (p.1 / δ - 1) ((ℓ - p.1) / δ - 1))) *
        max 0 (min 1 ((p.2.1 - b) / δ - 1)) := ⟨_, rfl⟩
  have hχc : Continuous χ := by
    rw [hχdef]
    fun_prop
  have hmul1 : ∀ x z : ℝ, x ≤ 1 → 0 ≤ z → z ≤ 1 → x * z ≤ 1 :=
    fun x z hx hz0 hz => (mul_le_mul hx hz hz0 zero_le_one).trans_eq (mul_one 1)
  have hm01 : ∀ x : ℝ, 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 :=
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ0 : ∀ p, 0 ≤ χ p := fun p => by
    rw [hχdef]
    exact mul_nonneg (hm01 _).1 (hm01 _).1
  have hχ1 : ∀ p, χ p ≤ 1 := fun p => by
    rw [hχdef]
    exact hmul1 _ _ (hm01 _).2 (hm01 _).1 (hm01 _).2
  have hχone : ∀ p : NSplitConeModel (n - 2), 2 * δ ≤ p.1 → p.1 ≤ ℓ - 2 * δ →
      b + 2 * δ ≤ p.2.1 → χ p = 1 := by
    intro p e1 e2 e3
    have f1 : 1 ≤ p.1 / δ - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hδ]
      linarith
    have f2 : 1 ≤ (ℓ - p.1) / δ - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hδ]
      linarith
    have f3 : 1 ≤ (p.2.1 - b) / δ - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hδ]
      linarith
    rw [hχdef]
    dsimp only
    rw [min_eq_left (le_min f1 f2), min_eq_left f3, max_eq_right zero_le_one, one_mul]
  have hχpos : ∀ p : NSplitConeModel (n - 2), χ p ≠ 0 →
      δ ≤ p.1 ∧ p.1 ≤ ℓ - δ ∧ b + δ ≤ p.2.1 := by
    intro p hp
    by_contra hn
    apply hp
    rw [hχdef]
    dsimp only
    simp only [not_and_or, not_le] at hn
    rcases hn with e | e | e
    · have e' : p.1 / δ - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hδ]
        linarith
      rw [max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans e')), zero_mul]
    · have e' : (ℓ - p.1) / δ - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hδ]
        linarith
      rw [max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans e')), zero_mul]
    · have e' : (p.2.1 - b) / δ - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hδ]
        linarith
      rw [max_eq_left ((min_le_right _ _).trans e'), mul_zero]
  -- the main part of the test
  obtain ⟨g, hgdef⟩ : ∃ g : NSplitConeModel (n - 2) → ℝ, g = fun p => h p * χ p :=
    ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hgdef]
    exact h.continuous.mul hχc
  have hgcs : HasCompactSupport g := by
    rw [hgdef]
    exact h.hasCompactSupport.mul_right
  have hg0 : ∀ p, 0 ≤ g p := fun p => by
    rw [hgdef]
    exact mul_nonneg (hpos p) (hχ0 p)
  have hg1 : ∀ p, g p ≤ 1 := fun p => by
    rw [hgdef]
    exact hmul1 _ _ (h1 p) (hχ0 p) (hχ1 p)
  have hgh : ∀ p, g p ≤ h p := fun p => by
    rw [hgdef]
    exact mul_le_of_le_one_right (hpos p) (hχ1 p)
  have hgO : tsupport g ⊆ nOpenSector (n - 2) ℓ b := by
    have hcl : IsClosed {p : NSplitConeModel (n - 2) |
        δ ≤ p.1 ∧ p.1 ≤ ℓ - δ ∧ b + δ ≤ p.2.1} :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          (isClosed_le continuous_const continuous_snd.fst))
    refine (closure_minimal (fun p hp => hχpos p ?_) hcl).trans fun p hp => ?_
    · rw [Function.mem_support, hgdef] at hp
      exact right_ne_zero_of_mul hp
    · exact ⟨⟨by linarith [hp.1], by linarith [hp.2.1]⟩, by linarith [hp.2.2]⟩
  have hGc := nSectorTransport_continuous S hγ hb.le hgc hgcs hgO
  have hGcs := nSectorTransport_hasCompactSupport S hγ hb.le hgcs hgO
  let GC : CompactlySupportedContinuousMap S.Limit ℝ :=
    ⟨⟨nSectorTransport S γ ℓ b g, hGc⟩, hGcs⟩
  have hmain := tendsto_lintegral_of_tests _ _ (fun g g0 g1 => S.tests g g0 g1) hK₀ hK₀pos GC
    (nSectorTransport_nonneg S hg0) (nSectorTransport_le_one S hg1)
  obtain ⟨Lm, hLmdef⟩ : ∃ Lm, Lm =
      ∫⁻ p in {p : NSplitConeModel (n - 2) | b < p.2.1}, ENNReal.ofReal (g p) ∂ν := ⟨_, rfl⟩
  have hmain' : Tendsto (fun i => ∫⁻ p, ENNReal.ofReal (g p) ∂nSectorRowMeasure S γ ℓ b i)
      atTop (𝓝 Lm) := by
    rw [hLmdef, setLIntegral_openSector_eq S hγ hMeas hb.le hgc hgcs hgO]
    exact hmain.congr fun i => (lintegral_nSectorRowMeasure_eq S hγ hb.le i hgc hgO).symm
  -- the remainder near the cut and near `r = b`
  set Gs : Set (NSplitConeModel (n - 2)) := Metric.closedBall 0 R0 ∩
    {p | p.1 < 2 * δ ∨ ℓ - 2 * δ < p.1 ∨ p.2.1 < b + 2 * δ} with hGsdef
  have hGsm : MeasurableSet Gs :=
    Metric.isClosed_closedBall.measurableSet.inter
      ((measurableSet_lt measurable_fst measurable_const).union
        ((measurableSet_lt measurable_const measurable_fst).union
          (measurableSet_lt measurable_snd.fst measurable_const)))
  have herr_pt : ∀ p, ENNReal.ofReal (h p * (1 - χ p)) ≤
      Gs.indicator (1 : NSplitConeModel (n - 2) → ℝ≥0∞) p := by
    intro p
    by_cases hp : p ∈ Gs
    · rw [indicator_of_mem hp, Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (hmul1 _ _ (h1 p) (by linarith [hχ1 p]) (by linarith [hχ0 p]))
    · rw [indicator_of_notMem hp]
      by_cases hpB : p ∈ Metric.closedBall (0 : NSplitConeModel (n - 2)) R0
      · have hn : ¬ (p.1 < 2 * δ ∨ ℓ - 2 * δ < p.1 ∨ p.2.1 < b + 2 * δ) :=
          fun h' => hp ⟨hpB, h'⟩
        simp only [not_or, not_lt] at hn
        rw [hχone p hn.1 hn.2.1 hn.2.2, sub_self, mul_zero, ENNReal.ofReal_zero]
      · rw [hsupp p hpB, zero_mul, ENNReal.ofReal_zero]
  have hGsE : ∀ p ∈ Gs, p ∈ nConeSector (n - 2) ℓ → b < p.2.1 → p ∈ Eδ δ := by
    intro p hp hsec hbr
    obtain ⟨hr, hu⟩ := hpr p hp.1
    refine ⟨⟨⟨hsec.2.1, hsec.2.2.le⟩, ⟨hbr.le, hr⟩, mem_closedBall_zero_iff.2 hu⟩, ?_⟩
    rcases hp.2 with h' | h' | h'
    · exact Or.inl h'.le
    · exact Or.inr (Or.inl h'.le)
    · exact Or.inr (Or.inr h'.le)
  have hTm : MeasurableSet {p : NSplitConeModel (n - 2) | b < p.2.1} :=
    measurableSet_lt measurable_const measurable_snd.fst
  have hlim_err : ∫⁻ p in {p : NSplitConeModel (n - 2) | b < p.2.1},
      ENNReal.ofReal (h p * (1 - χ p)) ∂ν ≤ ν (Eδ δ) := by
    calc _ ≤ ∫⁻ p in {p : NSplitConeModel (n - 2) | b < p.2.1}, Gs.indicator 1 p ∂ν :=
          lintegral_mono herr_pt
      _ = ν (Gs ∩ {p | b < p.2.1}) := by
          rw [lintegral_indicator_one hGsm, Measure.restrict_apply hGsm]
      _ ≤ ν (Eδ δ ∪ (nConeSector (n - 2) ℓ)ᶜ) := measure_mono fun p hp => by
          by_cases hs : p ∈ nConeSector (n - 2) ℓ
          · exact Or.inl (hGsE p hp.1 hs hp.2)
          · exact Or.inr hs
      _ ≤ ν (Eδ δ) + ν (nConeSector (n - 2) ℓ)ᶜ := measure_union_le _ _
      _ = ν (Eδ δ) := by rw [hνdef, nSplitConeMeasure_compl_sector, add_zero]
  have hKδc : IsCompact (nConeSectorMap S γ '' Eδ δ) :=
    (hEc δ).image_of_continuousOn ((nConeSectorMap_continuousOn S hγ).mono
      fun p hp => hb.trans_le hp.1.2.1.1)
  have hKδν := (limitGaussian_image_le S hγ hMeas (hEc δ)
    (fun q hq => ⟨hq.1.1, hb.trans_le hq.1.2.1.1⟩)
    (fun q hq _ => ⟨⟨⟨le_rfl, hγ.length_pos.le⟩, hq.1.2⟩,
      Or.inl (show (0 : ℝ) ≤ 2 * δ by linarith)⟩)).trans_lt hmδ
  have hevK := eventually_measure_lt_of_tests _ _ (fun g g0 g1 => S.tests g g0 g1) hK₀ hK₀pos
    hKδc hKδν
  -- the splitting
  have hsplit_pt : ∀ p, ENNReal.ofReal (h p) =
      ENNReal.ofReal (g p) + ENNReal.ofReal (h p * (1 - χ p)) := by
    intro p
    rw [← ENNReal.ofReal_add (hg0 p) (mul_nonneg (hpos p) (by linarith [hχ1 p])), hgdef]
    dsimp only
    congr 1
    ring
  have hgm : Measurable fun p => ENNReal.ofReal (g p) := hgc.measurable.ennreal_ofReal
  have hrow_split : ∀ i, ∫⁻ p, ENNReal.ofReal (h p) ∂nSectorRowMeasure S γ ℓ b i =
      ∫⁻ p, ENNReal.ofReal (g p) ∂nSectorRowMeasure S γ ℓ b i +
        ∫⁻ p, ENNReal.ofReal (h p * (1 - χ p)) ∂nSectorRowMeasure S γ ℓ b i := fun i => by
    rw [← lintegral_add_left hgm]
    exact lintegral_congr fun p => hsplit_pt p
  have hL_split : ∫⁻ p in {p : NSplitConeModel (n - 2) | b < p.2.1}, ENNReal.ofReal (h p) ∂ν =
      Lm + ∫⁻ p in {p : NSplitConeModel (n - 2) | b < p.2.1},
        ENNReal.ofReal (h p * (1 - χ p)) ∂ν := by
    rw [hLmdef, ← lintegral_add_left hgm]
    exact lintegral_congr fun p => hsplit_pt p
  have hLm_le : Lm ≤
      ∫⁻ p in {p : NSplitConeModel (n - 2) | b < p.2.1}, ENNReal.ofReal (h p) ∂ν := by
    rw [hL_split]
    exact le_self_add
  have hLm : Lm ≠ ⊤ := ne_top_of_le_ne_top hL hLm_le
  have hmain2 := (ENNReal.tendsto_nhds hLm).1 hmain' (ε / 2) hη
  filter_upwards [hmain2, hevK] with i hi hiK
  have herr : ∫⁻ p, ENNReal.ofReal (h p * (1 - χ p)) ∂nSectorRowMeasure S γ ℓ b i ≤ ε / 2 :=
    (lintegral_mono herr_pt).trans ((lintegral_indicator_one hGsm).le.trans
      ((nSectorRowMeasure_le_of_mapsTo S hγ b i hGsm hKδc.isClosed fun p hp =>
        ⟨p, hGsE p hp.1 ⟨hp.2.1.1.1, hp.2.1.2⟩ hp.2.2, rfl⟩).trans hiK.le))
  rw [hrow_split i]
  constructor
  · rw [tsub_le_iff_right, hL_split]
    calc Lm + ∫⁻ p in {p : NSplitConeModel (n - 2) | b < p.2.1},
          ENNReal.ofReal (h p * (1 - χ p)) ∂ν
        ≤ (∫⁻ p, ENNReal.ofReal (g p) ∂nSectorRowMeasure S γ ℓ b i + ε / 2) + ε / 2 :=
          add_le_add (tsub_le_iff_right.1 hi.1) (hlim_err.trans hmδ.le)
      _ = ∫⁻ p, ENNReal.ofReal (g p) ∂nSectorRowMeasure S γ ℓ b i + ε := by
          rw [add_assoc, ENNReal.add_halves]
      _ ≤ _ := add_le_add le_self_add le_rfl
  · calc _ ≤ (Lm + ε / 2) + ε / 2 := add_le_add hi.2 herr
      _ = Lm + ε := by rw [add_assoc, ENNReal.add_halves]
      _ ≤ _ := add_le_add hLm_le le_rfl

/-- **The truncated sector tests, dimension `n`**: the frozen
`NConeSectorTruncationStatementGen E n`, from the glue `nConeSectorTruncationGen_of_children`
and its two children proved here and in `NConeSectorRowVertexProof.lean`. -/
theorem nConeSectorTruncationGen_proved (n : ℕ) : NConeSectorTruncationStatementGen.{u} E n :=
  nConeSectorTruncationGen_of_children n (nConeSectorFixedTruncationGen_proved n)
    (nConeSectorRowVertexGen_proved n)

end RicciFlow.Bamler.Structure
