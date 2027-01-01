/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeSectorTruncationProof
import RicciFlow.Bamler.Structure.ConeLimitGenProved
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityTwoGenAlong
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeProof
import RicciFlow.Bamler.Structure.CodimTwoFrontierGeneric
import RicciFlow.Analysis.Manifold.ArcLengthCircleProof

/-! # The cone-link charts `hCharts`, closed over the dimension-`n` route

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_4_weaker`
(Proposition 17.3), lines ~7303–7316: `Thm_limit_from_almost_cone` (Theorem 15.80) with
`k = n - 2` at `Δ = 2` gives the cone form `ℛ ≅ (C(N) × ℝ²) × ℝ₋` over a compact
one-dimensional link, and the charts of one link circle's cone sector are the frozen
`TwoSplitConeLinkChartsStatement E` (`hCharts`, `Prop173ConeLink.lean`).

**Route.** The dimension-`n` assembly `nSplitConeLinkCharts_of_coneLimitGen'`
(`Prop173StagedChartsGen.lean`) at `n = 4` gives `NSplitConeLinkChartsStatementGen E 4`.
The bridge `twoSplitConeLinkCharts_of_nSplitGen` transports it to the four-dimensional
`TwoSplitConeLinkChartsStatement E` through the linear coordinate change
`(θ, r, u₁, u₂) ↦ (θ, r, (u₁, u₂))` (`twoSplitPolarCLE`), which is volume preserving and
carries the cone quadratic form, potential and Gaussian density of the one model to the other.
This bypasses the four-dimensional children `ConeSectorGeometryStatement` and
`ConeSectorTestsStatement`: their dimension-`n` versions are what the route consumes.

Discharged, with no hypotheses:
* the diagonal cone premise `SplitConeLimitStatementGen' E 4 2 1 2`
  (`splitConeLimitStatementGen'_two_proved`, `ConeLimitGenProved.lean`);
* `ArcLengthCircleStatement` (`arcLengthCircleStatement`, `ArcLengthCircleProof.lean`);
* `NConeSectorGeometryStatementGen E 4` (`nConeSectorGeometryGen_sector`);
* in the working assumption at `Δ = 2` (`workingAssumptionTwo_frontierGen`):
  `hFlatG` (`codimTwoFlatLimitScalarGen_along`, via `limitRowRegularStar`) and `hDegG`
  (`codimTwoHalfSpaceDegreeGen`).

No level-`2` §15 premise (`Thm1528NullSliceAE`, `Thm1550`, `Thm1560Static`, `Thm1569`) and
no `CanonicalSplittingRegularity 4 2` is used: the staged statement drops them.

**Open leaves of `twoSplitConeLinkCharts_closed`.**
* `hConeLimG : CodimTwoConeSliceLimitStatementGen E 4`
  (`CodimTwoStaticConeGeneric.lean:153`; owner C; already a leaf of C's frontier consumers);
* `hPull : PullbackMetricTransferStatement`
  (`Analysis/Manifold/PullbackMetricTransfer.lean:39`; generic, Analysis);
* `hMeas : NConeSectorMeasureStatementGen E 4` (`Prop173ConeSectorGen.lean:199`; owner A);
* `hFix : NConeSectorFixedTruncationStatementGen E 4`
  (`Prop173ConeSectorTruncationProof.lean:335`; owner A);
* `hVert : NConeSectorRowVertexStatementGen E 4`
  (`Prop173ConeSectorTruncationProof.lean:367`; owner A).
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

/-! ## The coordinate change between the two cone models -/

/-- The pair `(u₁, u₂) ↦ u` as a continuous linear equivalence `ℝ × ℝ ≃L ℝ²`. -/
def splitPairCLE : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

theorem splitPairCLE_apply (u : ℝ × ℝ) : splitPairCLE u = splitPair u := by
  ext j
  fin_cases j <;> simp [splitPairCLE, splitPair]

/-- The coordinate change `(θ, r, u₁, u₂) ↦ (θ, r, (u₁, u₂))` from `TwoSplitConeModel` to
`NSplitConeModel 2`. -/
def twoSplitPolarCLE : TwoSplitConeModel ≃L[ℝ] NSplitConeModel 2 :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr splitPairCLE)

theorem twoSplitPolarCLE_apply (p : TwoSplitConeModel) :
    twoSplitPolarCLE p = (p.1, p.2.1, splitPair p.2.2) := by
  simp [twoSplitPolarCLE, splitPairCLE_apply]

theorem twoSplitPolarCLE_fst (p : TwoSplitConeModel) : (twoSplitPolarCLE p).1 = p.1 := by
  rw [twoSplitPolarCLE_apply]

theorem twoSplitPolarCLE_snd_fst (p : TwoSplitConeModel) :
    (twoSplitPolarCLE p).2.1 = p.2.1 := by
  rw [twoSplitPolarCLE_apply]

theorem twoSplitPolarCLE_coord_zero (p : TwoSplitConeModel) :
    (twoSplitPolarCLE p).2.2 0 = p.2.2.1 := by
  rw [twoSplitPolarCLE_apply, splitPair_zero]

theorem twoSplitPolarCLE_coord_one (p : TwoSplitConeModel) :
    (twoSplitPolarCLE p).2.2 1 = p.2.2.2 := by
  rw [twoSplitPolarCLE_apply, splitPair_one]

theorem twoSplitPolarCLE_shift (p : TwoSplitConeModel) (ℓ : ℝ) :
    twoSplitPolarCLE (p.1 + ℓ, p.2) =
      ((twoSplitPolarCLE p).1 + ℓ, (twoSplitPolarCLE p).2) := by
  rw [twoSplitPolarCLE_apply, twoSplitPolarCLE_apply]

theorem nSplitConeQuadratic_twoSplitPolar (p v : TwoSplitConeModel) :
    nSplitConeQuadratic (twoSplitPolarCLE p) (twoSplitPolarCLE v) =
      twoSplitConeQuadratic p v := by
  rw [twoSplitPolarCLE_apply, twoSplitPolarCLE_apply]
  simp only [nSplitConeQuadratic, twoSplitConeQuadratic, norm_splitPair_sq]
  ring

theorem nSplitConePotential_twoSplitPolar (W τ : ℝ) (p : TwoSplitConeModel) :
    nSplitConePotential W τ (twoSplitPolarCLE p) = twoSplitConePotential W τ p := by
  rw [twoSplitPolarCLE_apply]
  simp only [nSplitConePotential, twoSplitConePotential, norm_splitPair_sq]
  ring

theorem nSplitConeDensity_twoSplitPolar (ℓ W τ : ℝ) (p : TwoSplitConeModel) :
    nSplitConeDensity 2 ℓ W τ (twoSplitPolarCLE p) = twoSplitConeDensity ℓ W τ p := by
  have hp : (4 * Real.pi * τ) ^ (-(((2 : ℕ) : ℝ) + 2) / 2) = (4 * Real.pi * τ)⁻¹ ^ 2 := by
    rw [show -(((2 : ℕ) : ℝ) + 2) / 2 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    rw [zpow_neg, inv_pow, zpow_two, sq]
  simp only [nSplitConeDensity, twoSplitConeDensity, nSplitConePotential_twoSplitPolar, hp,
    twoSplitPolarCLE_fst, twoSplitPolarCLE_snd_fst]

/-- The coordinate change as a measurable equivalence. -/
def twoSplitPolarME : TwoSplitConeModel ≃ᵐ NSplitConeModel 2 :=
  twoSplitPolarCLE.toHomeomorph.toMeasurableEquiv

theorem twoSplitPolarME_coe : ⇑twoSplitPolarME = ⇑twoSplitPolarCLE := rfl

theorem twoSplitPolarME_symm_coe : ⇑twoSplitPolarME.symm = ⇑twoSplitPolarCLE.symm := rfl

/-- The coordinate change preserves Lebesgue measure. -/
theorem twoSplitPolar_measurePreserving :
    MeasurePreserving twoSplitPolarME (volume : Measure TwoSplitConeModel) volume := by
  have hpair0 := (PiLp.volume_preserving_toLp (Fin 2)).comp
    (MeasurePreserving.symm _ (volume_preserving_finTwoArrow ℝ))
  have hpairEq : ((fun x : Fin 2 → ℝ => WithLp.toLp 2 x) ∘
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) = splitPair := by
    funext u
    rw [← splitPairCLE_apply]
    rfl
  rw [hpairEq] at hpair0
  have hprod := (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((MeasurePreserving.id (volume : Measure ℝ)).prod hpair0)
  have hfun : (Prod.map id (Prod.map id splitPair) : TwoSplitConeModel → NSplitConeModel 2) =
      ⇑twoSplitPolarME := by
    funext p
    rw [twoSplitPolarME_coe, twoSplitPolarCLE_apply]
    rfl
  rw [hfun] at hprod
  exact hprod

/-- The four-dimensional Gaussian sector measure is the transport of the dimension-`n` one. -/
theorem twoSplitConeMeasure_map (ℓ W τ : ℝ) :
    (twoSplitConeMeasure ℓ W τ).map twoSplitPolarME = nSplitConeMeasure 2 ℓ W τ := by
  ext s hs
  rw [twoSplitPolarME.map_apply, twoSplitConeMeasure, nSplitConeMeasure,
    withDensity_apply _ (hs.preimage twoSplitPolarME.measurable), withDensity_apply _ hs]
  have hd : (fun p => ENNReal.ofReal (twoSplitConeDensity ℓ W τ p)) =
      fun p => ENNReal.ofReal (nSplitConeDensity 2 ℓ W τ (twoSplitPolarME p)) := by
    funext p
    rw [twoSplitPolarME_coe, nSplitConeDensity_twoSplitPolar]
  rw [hd]
  exact twoSplitPolar_measurePreserving.setLIntegral_comp_preimage_emb
    twoSplitPolarME.measurableEmbedding (fun q => ENNReal.ofReal (nSplitConeDensity 2 ℓ W τ q)) s

/-! ## Restricted measures under a measurable change of coordinates -/

/-- A measurable equivalence restricts to the preimage of a set. -/
def preimageSubtypeME {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    (D : Set β) : (e ⁻¹' D) ≃ᵐ D where
  toEquiv := e.toEquiv.subtypeEquiv fun _ => Iff.rfl
  measurable_toFun := (e.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (e.symm.measurable.comp measurable_subtype_coe).subtype_mk

theorem comap_comp_measurableEquiv {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : β → γ} (hf : MeasurableEmbedding f) (G : α ≃ᵐ β)
    (μ : Measure γ) : μ.comap (f ∘ G) = (μ.comap f).map G.symm := by
  ext s hs
  rw [(hf.comp G.measurableEmbedding).comap_apply, G.symm.map_apply, hf.comap_apply,
    ← G.image_eq_preimage_symm, Set.image_comp]

/-- Test integrals of a chart read through a measurable change of coordinates. -/
theorem integral_map_val_comap_preimage {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (e : α ≃ᵐ β) (D : Set β) (f : β → γ)
    (hf : MeasurableEmbedding (D.domRestrict f)) (μ : Measure γ) (h : α → ℝ) :
    ∫ p, h p ∂(Measure.map Subtype.val (μ.comap ((e ⁻¹' D).domRestrict (f ∘ e)))) =
      ∫ q, h (e.symm q) ∂(Measure.map Subtype.val (μ.comap (D.domRestrict f))) := by
  have hF : (e ⁻¹' D).domRestrict (f ∘ e) = D.domRestrict f ∘ preimageSubtypeME e D := rfl
  have hval : (Subtype.val ∘ (preimageSubtypeME e D).symm : D → α) = e.symm ∘ Subtype.val :=
    rfl
  rw [hF, comap_comp_measurableEquiv hf, Measure.map_map measurable_subtype_coe
    (preimageSubtypeME e D).symm.measurable, hval,
    ← Measure.map_map e.symm.measurable measurable_subtype_coe, integral_map_equiv]

/-! ## The bridge from `n = 4` -/

local notation "𝔢" => twoSplitPolarCLE

/-- **Cone-link charts with `k = 2` give the four-dimensional cone-link charts.** The charts
are read through the coordinate change `twoSplitPolarCLE`. -/
theorem nonempty_twoSplitConeLinkCharts_of_nSplit {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (C : NSplitConeLinkCharts X y t) :
    Nonempty (TwoSplitConeLinkCharts X y t) := by
  have hec : Continuous 𝔢 := twoSplitPolarCLE.continuous
  have himg : ∀ K : Set TwoSplitConeModel, IsCompact K → K ⊆ {p | 0 < p.2.1} →
      IsCompact (𝔢 '' K) ∧ 𝔢 '' K ⊆ {q | 0 < q.2.1} := fun K hK hKs =>
    ⟨hK.image hec, by
      rintro _ ⟨p, hp, rfl⟩
      change 0 < (twoSplitPolarCLE p).2.1
      rw [twoSplitPolarCLE_snd_fst]
      exact hKs hp⟩
  refine ⟨{
    subsequence := C.subsequence
    strictMono := C.strictMono
    entropy := C.entropy
    entropy_converges := C.entropy_converges
    length := C.length
    length_pos := C.length_pos
    age := C.age
    age_pos := C.age_pos
    time_converges := C.time_converges
    chart := fun i => C.chart i ∘ 𝔢
    periodic := fun i p => by
      change C.chart i (twoSplitPolarCLE (p.1 + C.length, p.2)) = C.chart i (twoSplitPolarCLE p)
      rw [twoSplitPolarCLE_shift]
      exact C.periodic i _
    openDomain := fun i => 𝔢 ⁻¹' C.openDomain i
    openDomain_open := fun i => (C.openDomain_open i).preimage hec
    openDomain_subset := fun i p hp => by
      have := C.openDomain_subset i hp
      change 0 < (twoSplitPolarCLE p).2.1 at this
      rwa [twoSplitPolarCLE_snd_fst] at this
    exhausts := fun K hK hKs => by
      obtain ⟨hK', hKs'⟩ := himg K hK hKs
      filter_upwards [C.exhausts _ hK' hKs'] with i hi p hp
      exact hi ⟨p, hp, rfl⟩
    smooth := fun i =>
      (C.smooth i).comp twoSplitPolarCLE.contDiff.contMDiff.contMDiffOn fun _ hp => hp
    metric_converges := fun K hK hKs ε hε => by
      obtain ⟨hK', hKs'⟩ := himg K hK hKs
      set c := ‖(𝔢 : TwoSplitConeModel →L[ℝ] NSplitConeModel 2)‖ with hc
      have hc1 : 0 < c ^ 2 + 1 := by positivity
      filter_upwards [C.exhausts _ hK' hKs',
        C.metric_converges _ hK' hKs' (ε / (c ^ 2 + 1)) (by positivity)] with i hsub hi p hp v
      have hd : MDifferentiableAt 𝓘(ℝ, NSplitConeModel 2) 𝓘(ℝ, E) (C.chart i) (𝔢 p) :=
        ((C.smooth i).contMDiffAt ((C.openDomain_open i).mem_nhds
          (hsub ⟨p, hp, rfl⟩))).mdifferentiableAt (by simp)
      have hD : mfderiv 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) (C.chart i ∘ 𝔢) p v =
          mfderiv 𝓘(ℝ, NSplitConeModel 2) 𝓘(ℝ, E) (C.chart i) (𝔢 p) (𝔢 v) := by
        have h := mfderiv_comp p hd twoSplitPolarCLE.mdifferentiableAt
        rw [twoSplitPolarCLE.mfderiv_eq] at h
        rw [h]
        rfl
      have hb := hi (𝔢 p) ⟨p, hp, rfl⟩ (𝔢 v)
      have hn : ‖𝔢 v‖ ≤ c * ‖v‖ :=
        (𝔢 : TwoSplitConeModel →L[ℝ] NSplitConeModel 2).le_opNorm v
      have hn2 : ‖𝔢 v‖ ^ 2 ≤ (c ^ 2 + 1) * ‖v‖ ^ 2 := by
        have h1 : ‖𝔢 v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        nlinarith [sq_nonneg ‖v‖]
      rw [nSplitConeQuadratic_twoSplitPolar] at hb
      change |((X (C.subsequence i)).data.S.base.metric (t (C.subsequence i))).inner
          (C.chart i (𝔢 p)) (mfderiv 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) (C.chart i ∘ 𝔢) p v)
          (mfderiv 𝓘(ℝ, TwoSplitConeModel) 𝓘(ℝ, E) (C.chart i ∘ 𝔢) p v) -
        twoSplitConeQuadratic p v| ≤ ε * ‖v‖ ^ 2
      rw [hD]
      calc _ ≤ ε / (c ^ 2 + 1) * ‖𝔢 v‖ ^ 2 := hb
        _ ≤ ε / (c ^ 2 + 1) * ((c ^ 2 + 1) * ‖v‖ ^ 2) := by gcongr
        _ = ε * ‖v‖ ^ 2 := by field_simp
    coordinate_converges := fun K hK hKs ε hε => by
      obtain ⟨hK', hKs'⟩ := himg K hK hKs
      filter_upwards [C.coordinate_converges _ hK' hKs' ε hε] with i hi p hp
      have h0 := hi (𝔢 p) ⟨p, hp, rfl⟩ 0
      have h1 := hi (𝔢 p) ⟨p, hp, rfl⟩ 1
      rw [twoSplitPolarCLE_coord_zero] at h0
      rw [twoSplitPolarCLE_coord_one] at h1
      exact ⟨h0, h1⟩
    potential_converges := fun K hK hKs ε hε => by
      obtain ⟨hK', hKs'⟩ := himg K hK hKs
      filter_upwards [C.potential_converges _ hK' hKs' ε hε] with i hi p hp
      have h0 := hi (𝔢 p) ⟨p, hp, rfl⟩
      rw [nSplitConePotential_twoSplitPolar] at h0
      exact h0
    domain := fun i => twoSplitPolarME ⁻¹' C.domain i
    domain_subset := fun i p hp => by
      have := C.domain_subset i hp
      refine ⟨this.1, ?_⟩
      have h2 := this.2
      change (twoSplitPolarCLE p).1 ∈ Ico 0 C.length at h2
      rw [twoSplitPolarCLE_fst] at h2
      exact h2
    chart_embedding := fun i =>
      (C.chart_embedding i).comp
        (preimageSubtypeME twoSplitPolarME (C.domain i)).measurableEmbedding
    tests := fun h h0 h1 => by
      let h' : CompactlySupportedContinuousMap (NSplitConeModel 2) ℝ :=
        ⟨⟨h ∘ twoSplitPolarME.symm, h.continuous.comp twoSplitPolarCLE.symm.continuous⟩,
          h.hasCompactSupport.comp_homeomorph twoSplitPolarCLE.symm.toHomeomorph⟩
      have h0' : 0 ≤ h' := CompactlySupportedContinuousMap.le_def.2 fun q =>
        CompactlySupportedContinuousMap.le_def.1 h0 _
      have h1' : ∀ q, h' q ≤ 1 := fun q => h1 _
      have hlim : ∫ q, h' q ∂nSplitConeMeasure 2 C.length C.entropy C.age =
          ∫ p, h p ∂twoSplitConeMeasure C.length C.entropy C.age := by
        rw [← twoSplitConeMeasure_map, integral_map_equiv]
        congr 1
      rw [← hlim]
      refine (C.tests h' h0' h1').congr fun i => ?_
      exact (integral_map_val_comap_preimage twoSplitPolarME (C.domain i) (C.chart i)
        (C.chart_embedding i) _ h).symm }⟩

/-- **The bridge `NSplitConeLinkChartsStatementGen E 4 → TwoSplitConeLinkChartsStatement E`.** -/
theorem twoSplitConeLinkCharts_of_nSplitGen (h : NSplitConeLinkChartsStatementGen.{u} E 4) :
    TwoSplitConeLinkChartsStatement.{u} E := by
  intro hdim A X δ y hrows t ht
  obtain ⟨C⟩ := h hdim (by norm_num) A X δ y (normalizedSplitRowsGen_two_iff.mpr hrows) t ht
  exact nonempty_twoSplitConeLinkCharts_of_nSplit C

/-! ## The closed `hCharts` -/

/-- **`hCharts` over its open leaves** (Bamler III, proof of Proposition 17.3, lines
~7303–7316). The cone premise, the arc-length circle, the sector geometry, `hFlatG` and
`hDegG` are proved; the open leaves are `hConeLimG` (C), the generic pullback-metric transfer,
and the three sector-test children (A). -/
theorem twoSplitConeLinkCharts_closed
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E 4)
    (hPull : PullbackMetricTransferStatement.{uE, u})
    (hMeas : NConeSectorMeasureStatementGen.{u} E 4)
    (hFix : NConeSectorFixedTruncationStatementGen.{u} E 4)
    (hVert : NConeSectorRowVertexStatementGen.{u} E 4) :
    TwoSplitConeLinkChartsStatement.{u} E := by
  intro hdim
  exact twoSplitConeLinkCharts_of_nSplitGen
    (nSplitConeLinkCharts_of_coneLimitGen' (splitConeLimitStatementGen'_two_proved 4)
      (workingAssumptionTwo_frontierGen hdim (codimTwoFlatLimitScalarGen_along (by norm_num))
        hConeLimG (codimTwoHalfSpaceDegreeGen 4))
      arcLengthCircleStatement (nConeSectorGeometryGen_sector 4) hPull
      (nConeSectorTestsGen_of_truncation_children 4 hMeas hFix hVert)) hdim

/-- **`hCharts` at C's consumer type** `TwoSplitConeLinkChartsStatement.{0} ℝ⁴`. -/
theorem twoSplitConeLinkCharts_closed_euclidean
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hPull : PullbackMetricTransferStatement.{0, 0})
    (hMeas : NConeSectorMeasureStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hFix : NConeSectorFixedTruncationStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4)
    (hVert : NConeSectorRowVertexStatementGen.{0} (EuclideanSpace ℝ (Fin 4)) 4) :
    TwoSplitConeLinkChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  twoSplitConeLinkCharts_closed hConeLimG hPull hMeas hFix hVert

end RicciFlow.Bamler.Structure
