/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkRateDecayFloorChildren
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkCoordSupScaleProof
import RicciFlow.Bamler.Structure.OriginalTransportEntropy
import RicciFlow.Bamler.Volume.Noncollapse
import RicciFlow.Geometry.Curvature.Metric.NormConversion

/-! # (κ1b-2-i-a) proved: the volume floor at the link points

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. This file proves the
frozen child `CentredLimitWindowLinkBallVolumeStatement`
(`CentredLimitWindowLinkRateDecayFloorChildren.lean`).

Write `m = φ(κ κ' ψ n)`, `xₙ = Lc.chart (κ κ' ψ n) x`, `T = zₘ + 1/2`, `sₘ` the splitting start
and `J_ε = [-5/8, -1/2 - ε]`. The steps are:

* **`P*` membership** (as in the proof of `centredLimitWindowLinkCoordSup'`): eventually, for every
  `s ∈ J_ε`, `(xₙ, T + s) ∈ P*(pₘ, zₘ; Λ', 1/2, 1/2)` for one `Λ'`.
* **Entropy transport** (`pointedNashEntropy_ge_of_transport_and_waiting_time`, with the kernel
  restricted to the regular slab `[sₘ, zₘ + 1]`, waiting time `1/4`, `W₁ ≤ 2Λ' √(1/4)` and the
  pole anchor `𝒩_{pₘ,zₘ}(zₘ - sₘ) ≥ -A`): `𝒩_{xₙ,T+s}(q²) ≥ -B` at `q = r/(8n)`.
* **Volume** (`volume_ball_ge_entropy_of_scalar_le`): `r_Rm ≥ r > nq` bounds the scalar curvature
  by `q⁻²` on `B(xₙ, q)`, so `|B(xₙ, q)| ≥ c(n) e^{-B} qⁿ`, and `q ≤ r/8`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open RicciFlow.Bamler.Volume
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The volume floor constant `c(n) e^{-B} (ρ/(8n))ⁿ` of one row. -/
private def lbvConst (n : ℕ) (A : ℝ) (Λ : ℝ≥0) (ρ : ℝ) : ℝ :=
  noncollapseVolumeConstant n * Real.exp (-waitingTransportNashBudget n A (2 * Λ) 2) *
    (ρ / (8 * n)) ^ n

private theorem lbvConst_pos {n : ℕ} (hn : 0 < n) (A : ℝ) (Λ : ℝ≥0) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < lbvConst n A Λ ρ := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold lbvConst
  have := noncollapseVolumeConstant_pos n
  positivity

/-- **One row.** A pole `(p, z)` with `𝒩_{p,z}(z - s₀) ≥ -A` on a regular slab `[s₀, z + 1]`,
a point `(x, t)`, `t ∈ [z - 1/2, z]`, in `P*(p, z; Λ, 1/2, 1/2)` with `r_Rm(x, t) ≥ ρ`: then
`|B_t(x, ρ/8)| ≥ lbvConst n A Λ ρ`. -/
private theorem lbv_row_volume [NeZero (Module.finrank ℝ E)] (X : ClosedUnitRicciSource.{u} E)
    {s₀ z t ρ A : ℝ} {p x : X.data.M} {Λ : ℝ≥0}
    (hka : X.kernelStart ≤ s₀) (h100 : s₀ + 100 ≤ z) (hb : z + 1 ≤ X.time)
    (hreg : Icc s₀ (z + 1) ⊆ X.domain.regular)
    (hN : -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel s₀ z p)
    (ht : t ∈ Icc (z - 1 / 2) z) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hrad : ENNReal.ofReal ρ ≤ curvatureRadius X.data.S x t)
    (hmem : (x, t) ∈ kernelParabolicNeighborhood X.isKernel (p, z) Λ (1 / 2) (1 / 2)) :
    ENNReal.ofReal (lbvConst (Module.finrank ℝ E) A Λ ρ) ≤
      sliceVolume X.data.S.base.metric t (riemannianBallOf (X.data.S.base.metric t) x (ρ / 8)) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hnR : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  set q : ℝ := ρ / (8 * Module.finrank ℝ E) with hqdef
  have hq : 0 < q := by positivity
  have hnq : (Module.finrank ℝ E : ℝ) * q = ρ / 8 := by
    rw [hqdef]; field_simp
  have hq8 : q ≤ ρ / 8 := by rw [← hnq]; nlinarith
  have hq2 : q ^ 2 ≤ 1 / 4 := by
    have h1 : q ≤ 1 / 8 := by linarith
    nlinarith
  have hKr : IsEvolvingHeatKernel X.data.S.base.metric s₀ (z + 1) X.kernel :=
    X.isKernel_restrict hka (by linarith) hb hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric s₀ (z + 1) :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo s₀ (z + 1) ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hcar : Icc s₀ (z + 1) ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have h12c : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  obtain ⟨_, _, _, _, _, hW⟩ : (x, t) ∈ kernelParabolicNeighborhood hKr (p, z) Λ (1 / 2) (1 / 2) :=
    by
      obtain ⟨_, _, h3, _, h5, h6⟩ := hmem
      exact ⟨by dsimp only; rw [h12c]; linarith, by dsimp only; linarith, h3,
        by dsimp only; linarith [ht.2], h5, h6⟩
  have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hD : ((2 * Λ : ℝ≥0) : ℝ) * Real.sqrt (1 / 4) = Λ := by
    rw [hsq]; push_cast; ring
  have htarget := pointedNashEntropy_ge_of_transport_and_waiting_time (2 * Λ) 2 X.data.S
    X.data.isSolution hKr hg hflow hcar (r := z - ((1 / 2 : ℝ≥0) : ℝ)) (T := z)
    (τ₀ := z - s₀) (δ := 1 / 4) (t := t) (ρ := q) (Y := A) (by norm_num)
    (by rw [h12c]; linarith) (by rw [h12c]; linarith) (by linarith) (by linarith)
    (by linarith) ⟨by rw [h12c]; exact ht.1, ht.2⟩ (by rw [h12c]; norm_num) hq
    hq2 hn p x (hW.le.trans hD.symm.le) (by rwa [sub_sub_cancel])
  -- the scalar curvature bound on `B(x, q)`
  have htc : t ∈ X.domain.carrier := hcar ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcr := isCurvatureRadius_of_lt X.data.S (mul_pos hnR hq)
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (by rw [hnq]; linarith)) hrad)
  have hscalar (w : X.data.M) (hw : w ∈ riemannianBallOf (X.data.S.base.metric t) x q) :
      metricScalarAt (X.data.S.family.metric t) w ≤ q⁻¹ ^ 2 := by
    have hwR : w ∈ riemannianBallOf (X.data.S.base.metric t) x
        ((Module.finrank ℝ E : ℝ) * q) :=
      hw.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith))
    have hcurv : curvDerivNorm 0 (X.data.S.base.metric t) w ≤
        ((Module.finrank ℝ E : ℝ) * q)⁻¹ ^ 2 := by
      change Real.sqrt (normSq0S (X.data.S.base.metric t) w 4 (X.data.S.base.rm04 t w)) ≤ _
      have htime : |t - t| ≤ ((Module.finrank ℝ E : ℝ) * q) ^ 2 := by
        simpa only [sub_self, abs_zero] using sq_nonneg ((Module.finrank ℝ E : ℝ) * q)
      exact hcr.2 t htc htime w hwR
    calc
      _ ≤ |metricScalarAt (X.data.S.base.metric t) w| := le_abs_self _
      _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
            curvDerivNorm 0 (X.data.S.base.metric t) w :=
        RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm _ _
      _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (((Module.finrank ℝ E : ℝ) * q)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hcurv (sq_nonneg _)
      _ = q⁻¹ ^ 2 := by field_simp
  have hv := volume_ball_ge_entropy_of_scalar_le X.data.S X.data.isSolution hKr hg hflow hcar hq
    (by linarith [ht.1]) (by linarith [ht.2]) hn x hscalar
  let μ := sliceVolume X.data.S.base.metric t
  have : IsFiniteMeasure μ :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      _
  have hle : lbvConst (Module.finrank ℝ E) A Λ ρ ≤
      μ.real (riemannianBallOf (X.data.S.base.metric t) x q) := by
    refine le_trans ?_ hv
    unfold lbvConst
    rw [← hqdef]
    have := noncollapseVolumeConstant_pos (Module.finrank ℝ E)
    gcongr
    exact htarget
  have hsmall : ENNReal.ofReal (lbvConst (Module.finrank ℝ E) A Λ ρ) ≤
      μ (riemannianBallOf (X.data.S.base.metric t) x q) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr hle
  exact hsmall.trans (measure_mono fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal hq8))


/-- The slab `[T + t', T + t]` of a row whose translated slab starts before `t' ≤ t < 0`. -/
private theorem lbv_slab {Y : ℝ} (X : LimitRow.{u} E Y) {t t' : ℝ} (hX : X.shiftStart < t')
    (ht : t < 0) :
    Icc (X.T + t') (X.T + t) ⊆ X.D.carrier ∧ Ioo (X.T + t') (X.T + t) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

/-- `P*` membership does not see the kernel's slab beyond its own time clauses: moving between
two slabs of the same kernel. -/
private theorem lbv_pstar_transfer (X : ClosedUnitRicciSource.{u} E) {a b c d : ℝ}
    (hK₁ : IsEvolvingHeatKernel X.data.S.base.metric a b X.kernel)
    (hK₂ : IsEvolvingHeatKernel X.data.S.base.metric c d X.kernel)
    {x₀ w : X.data.M × ℝ} {A Tm Tp : ℝ≥0}
    (hw : w ∈ kernelParabolicNeighborhood hK₁ x₀ A Tm Tp) (hc : c ≤ x₀.2 - Tm)
    (hd : x₀.2 ≤ d) (hwd : w.2 ≤ d) :
    w ∈ kernelParabolicNeighborhood hK₂ x₀ A Tm Tp := by
  obtain ⟨_, _, h3, _, h5, h6⟩ := hw
  exact ⟨hc, hd, h3, hwd, h5, h6⟩

/-- **(κ1b-2-i-a), proved** (see the module docstring). -/
theorem centredLimitWindowLinkBallVolume :
    CentredLimitWindowLinkBallVolumeStatement.{u} E := by
  intro _ _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim _ κ hκ c₀ q₀ hq₀ hc₀d hc₀t _ κ' hκ'
    c q hq yinf _ hint _ _ _ _ _ _ _ Lc hreach ψ hψ yS _ _ _ Φ _ _ _ _ x q' hl εw hεw _ ρ hρ0
    hρ1 hρev
  obtain ⟨A₀, hA₀⟩ := closedUnitRicciSourcePStarScaleTransport (E := E)
  obtain ⟨c', b, h₁, h₂, hI', h12, h58⟩ := hl
  have htol := h.limitRow_tolerance_tendsto Y hent
  have hR : R.times = Iic 0 := hlim.2.1
  -- the link interval is interior to the chart times (as in (κ1a))
  have hreg12 : R.flow.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
    c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have ho12 : (-1 / 2 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-1 / 2, h₁⟩) (h12 ▸ hreg12)
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-5 / 8, h₂⟩)
      (h58 ▸ ((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart).2)
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hI'
  have hint' : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c'.times := by
    intro t ht
    have hRt : R.times ∈ 𝓝 t := by
      rw [hR]
      exact Iic_mem_nhds (by linarith [ht.2])
    have hot : t ∈ c'.openTimes := by
      rcases eq_or_lt_of_le ht.1 with e1 | e1
      · exact e1 ▸ ho58
      rcases eq_or_lt_of_le ht.2 with e2 | e2
      · exact e2 ▸ ho12
      exact ⟨hIcc ht, mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset (Icc_mem_nhds e1 e2) hIcc)⟩
    have hh := hot.2
    rw [nhdsWithin_eq_nhds.2 hRt] at hh
    exact mem_interior_iff_mem_nhds.2 hh
  -- glued maps on the window `(-1, 0)`
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    (-1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y (h.limitRow Y hent) htol φ R C hlim (-1) N
        hlt hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  have hstar : ∀ (s : ℝ) (hs : s ∈ c'.times), s ∈ Icc (-5 / 8 : ℝ) (-1 / 2) →
      c'.toSpaceTime (b, ⟨s, hs⟩) ∈
        limitRowStar (h.limitRow Y hent) φ R C N (-1) hI hIn hcompat :=
    fun s hs hsI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c'.isRegularPoint (b, ⟨s, hs⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hsI))))
        (show s ∈ Ioo (-1) 0 from ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  -- the compact link segment and its `P*` radius
  set Tt : Set c'.times := Subtype.val ⁻¹' Icc (-5 / 8 : ℝ) (-1 / 2) with hTt
  have hTc : IsCompact Tt := by
    rw [Subtype.isCompact_iff, hTt, Subtype.image_preimage_coe, inter_eq_right.2 hIcc]
    exact isCompact_Icc
  set Sg : Set R.flow.SpaceTime := c'.toSpaceTime '' ({b} ×ˢ Tt) with hSg
  have hSc : IsCompact Sg :=
    (isCompact_singleton.prod hTc).image c'.isOpenEmbedding_toSpaceTime.continuous
  have hSstar : Sg ⊆ limitRowStar (h.limitRow Y hent) φ R C N (-1) hI hIn hcompat := by
    rintro _ ⟨⟨b', s⟩, ⟨hb', hs⟩, rfl⟩
    rw [mem_singleton_iff] at hb'
    subst hb'
    exact hstar s s.2 hs
  obtain ⟨Λ, hΛ⟩ := centredChartFamilyPStarRadius (E := E) hdim A X e y w T₀ L z p B δ D h Y
    hent φ R C hlim N hS hI hIn hcompat Dg Sg hSc hSstar
  -- the reach along `σ = κ ∘ κ' ∘ ψ`
  set σ : ℕ → ℕ := κ ∘ κ' ∘ ψ with hσdef
  have hσ : StrictMono σ := hκ.comp (hκ'.comp hψ)
  have hconv : CentredLimitPointsConverge C σ (fun _ => -5 / 8)
      (fun n => Lc.chart (σ n) x) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩)) := by
    rw [h58]
    exact (hreach x).comp hψ
  have h1 := limitRowConvergeImageClose htol hlim hlt Dg
    (hstar (-5 / 8) h₂ ⟨le_rfl, by norm_num⟩) hσ hconv
  -- the floor along the static points `Pₖ = Dg.map k (c'(b, -1/2))`
  obtain ⟨ρP, hρP, hflP⟩ := limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic Y
    (h.limitRow Y hent) htol φ R C hlim (-1) N hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c' b (-1 / 2) (-5 / 8) h₁ h₂ (by norm_num) hint' hstar
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρP ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set Lf : ℝ := Real.exp (Kc * (1 / 8)) with hLf
  have hLf0 : 0 < Lf := Real.exp_pos _
  have hLf1 : 1 ≤ Lf := Real.one_le_exp (by positivity)
  set R₀ : ℝ := ρP / 4 * Real.exp (-(Kc * (1 / 8))) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  set ε : ℝ := ρ / 8 with hε
  have hε0 : 0 < ε := by positivity
  set e₀ : ℝ := min R₀ (ε / Lf) with he₀
  have he₀0 : 0 < e₀ := lt_min hR₀0 (by positivity)
  have he₀ε : e₀ ≤ ε := (min_le_right _ _).trans (div_le_self hε0.le hLf1)
  have hst := limitRowImageWorldlineStatic (E := E) Y (h.limitRow Y hent) htol φ R C hlim
    (-1) N hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c' b (-1 / 2) (-5 / 8)
    h₁ h₂ (by norm_num) hint' hstar (e₀ / 2) (half_pos he₀0)
  -- `δ` eventually small for the `P*` bound with `Λ' = 2 A₀ + Λ`
  set Λ' : ℝ≥0 := 2 * A₀ + Λ with hΛ'
  have hσt := hσ.tendsto_atTop
  refine ⟨lbvConst (Module.finrank ℝ E) A Λ' ρ,
    lbvConst_pos (Nat.pos_of_ne_zero (NeZero.ne _)) A Λ' hρ0, ?_⟩
  filter_upwards [hσt.eventually (eventually_ge_atTop N), hσt.eventually hflP,
    hσt.eventually hst, h1 (e₀ / 2) (half_pos he₀0), hσt.eventually hΛ, hρev]
    with n hnN hnfl hnst hnx hnΛ hnρ s hs0
  have hs : s ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨hs0.1, by linarith [hs0.2, hεw]⟩
  have hT : (h.limitRow Y hent (φ (σ n))).T = (z (φ (σ n))).time + 1 / 2 := rfl
  have hXa : (h.limitRow Y hent (φ (σ n))).shiftStart < -1 := by
    have hh := hlt (σ n - N)
    rwa [Nat.sub_add_cancel hnN] at hh
  set P := Dg.map (σ n) (c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩)) with hP
  set xn := Lc.chart (σ n) x with hxn
  set Q := Dg.map (σ n) (c'.toSpaceTime (b, ⟨s, hIcc hs⟩)) with hQ
  -- closeness at `-5/8`
  have hc58 := hnst (-5 / 8) h₂ ⟨le_rfl, by norm_num⟩
  have hx58 : riemannianEDistOf
      ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + -5 / 8))
      (Dg.map (σ n) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) xn < ENNReal.ofReal (e₀ / 2) := hnx
  have hPx : riemannianEDistOf
      ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + -5 / 8)) P xn
          <
      ENNReal.ofReal e₀ := by
    calc riemannianEDistOf
          ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + -5 / 8))
              P xn
        ≤ riemannianEDistOf
            ((h.limitRow Y hent (φ (σ n))).S.base.metric
                ((h.limitRow Y hent (φ (σ n))).T + -5 / 8)) P
            (Dg.map (σ n) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) +
          riemannianEDistOf
            ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + -5 / 8))
            (Dg.map (σ n) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) xn :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (e₀ / 2) + ENNReal.ofReal (e₀ / 2) := by
          refine ENNReal.add_lt_add ?_ hx58
          rw [riemannianEDistOf_comm]
          exact hc58
      _ = ENNReal.ofReal e₀ := by
          rw [← ENNReal.ofReal_add (half_pos he₀0).le (half_pos he₀0).le, add_halves]
  -- forward static distortion up to `T + s`
  obtain ⟨hslab, hregs⟩ := lbv_slab (h.limitRow Y hent (φ (σ n))) (t := s) (t' := -5 / 8) (by
      linarith)
    (by linarith [hs.2])
  have hfl' : ∀ s' ∈ Icc ((h.limitRow Y hent (φ (σ n))).T + -5 / 8)
      ((h.limitRow Y hent (φ (σ n))).T + s),
      ENNReal.ofReal ρP ≤ curvatureRadius (h.limitRow Y hent (φ (σ n))).S P s' := by
    intro s' hs'
    have hh := hnfl (s' - (h.limitRow Y hent (φ (σ n))).T)
      ⟨le_sub_iff_add_le'.2 hs'.1, (sub_le_iff_le_add'.2 hs'.2).trans hs.2⟩
    rwa [show (h.limitRow Y hent (φ (σ n))).T + (s' - (h.limitRow Y hent (φ (σ n))).T) = s' by ring]
      at hh
  have hba : (h.limitRow Y hent (φ (σ n))).T + s - ((h.limitRow Y hent (φ (σ n))).T + -5 / 8) =
      s + 5 / 8 := by ring
  have hexp : Real.exp (-(Kc * (1 / 8))) ≤ Real.exp (-(Kc * (s + 5 / 8))) :=
    Real.exp_le_exp.2 (by nlinarith [hs.2])
  have hy : riemannianEDistOf
      ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + -5 / 8)) P xn
          <
      ENNReal.ofReal (ρP / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρP ^ 2 *
        ((h.limitRow Y hent (φ (σ n))).T + s - ((h.limitRow Y hent (φ (σ n))).T + -5 / 8))))) := by
    rw [hba]
    refine hPx.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hd := staticDistortionFwd_of_curvatureRadius_floor (h.limitRow Y hent (φ (σ n))).S
    (h.limitRow Y hent (φ (σ n))).isSolutionOn hρP
    (by linarith [hs.1]) hslab hregs P xn hfl' hy
  rw [hba] at hd
  have hEs : Real.exp (Kc * (s + 5 / 8)) ≤ Lf :=
    Real.exp_le_exp.2 (by nlinarith [hs.2])
  have hdist : riemannianEDistOf
      ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + s)) P xn <
          ENNReal.ofReal ε := by
    refine hd.trans_lt ?_
    calc ENNReal.ofReal (Real.exp (Kc * (s + 5 / 8))) *
          riemannianEDistOf
            ((h.limitRow Y hent (φ (σ n))).S.base.metric
                ((h.limitRow Y hent (φ (σ n))).T + -5 / 8)) P xn
        < ENNReal.ofReal (Real.exp (Kc * (s + 5 / 8))) * ENNReal.ofReal (ε / Lf) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top (hPx.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      _ ≤ ENNReal.ofReal Lf * ENNReal.ofReal (ε / Lf) := by gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul hLf0.le]
          congr 1
          field_simp
  -- `d(xₙ, Qₙ,ₛ) ≤ ρ/4`
  have hQP := hnst s (hIcc hs) hs
  have hxQ : riemannianEDistOf
      ((X (φ (σ n))).data.S.base.metric ((h.limitRow Y hent (φ (σ n))).T + s)) xn Q ≤
      ENNReal.ofReal (ρ / 4) := by
    have h2 : riemannianEDistOf
        ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + s)) xn Q <
        ENNReal.ofReal ε + ENNReal.ofReal ε := by
      calc riemannianEDistOf
            ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + s)) xn Q
          ≤ riemannianEDistOf
              ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + s))
                  xn P +
            riemannianEDistOf
              ((h.limitRow Y hent (φ (σ n))).S.base.metric ((h.limitRow Y hent (φ (σ n))).T + s)) P
                  Q :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal ε + ENNReal.ofReal ε := by
            refine ENNReal.add_lt_add ?_ ?_
            · rw [riemannianEDistOf_comm]
              exact hdist
            · rw [riemannianEDistOf_comm]
              exact hQP.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    rw [← ENNReal.ofReal_add hε0.le hε0.le, show ε + ε = ρ / 4 by rw [hε]; ring] at h2
    exact h2.le
  -- the row data at `T' = Tₙ + s`
  have hst' := h.start_add (φ (σ n))
  have hks := h.kernelStart (φ (σ n))
  have htm := h.time (φ (σ n))
  have hreg' : Icc ((h.limitRow Y hent (φ (σ n))).T + s - 1) ((h.limitRow Y hent (φ (σ n))).T + s +
      1) ⊆
      (X (φ (σ n))).domain.regular := fun r hr =>
    h.regular (φ (σ n)) ⟨by rw [hT] at hr; linarith [hr.1, hs.1],
      by rw [hT] at hr; linarith [hr.2, hs.2]⟩
  have ha' : (X (φ (σ n))).kernelStart ≤ (h.limitRow Y hent (φ (σ n))).T + s - 1 := by
    rw [hT]; linarith [hs.1]
  have hb' : (h.limitRow Y hent (φ (σ n))).T + s + 1 ≤ (X (φ (σ n))).time := by
    rw [hT]; linarith [hs.2]
  have hfloor := hnρ s hs0
  have hQ1 := hA₀ (X (φ (σ n))) ((h.limitRow Y hent (φ (σ n))).T + s) ρ
      ((h.limitRow Y hent (φ (σ n))).T + s) xn Q ha' hb'
    hreg' hρ0 hρ1 hfloor hxQ
    ⟨by nlinarith, le_rfl⟩
  have hx1 := hA₀ (X (φ (σ n))) ((h.limitRow Y hent (φ (σ n))).T + s) ρ
    ((h.limitRow Y hent (φ (σ n))).T + s) xn xn ha' hb' hreg' hρ0 hρ1 hfloor
    (by rw [riemannianEDistOf_self]; exact zero_le) ⟨by nlinarith, le_rfl⟩
  have hQ2 := hnΛ (c'.toSpaceTime (b, ⟨s, hIcc hs⟩)) ⟨(b, ⟨s, hIcc hs⟩), ⟨rfl, hs⟩, rfl⟩
  -- the kernel on the regular slab `[zₙ - 1, zₙ + 1]`
  have hgW : MetricFamilyLocallySmoothOn (X (φ (σ n))).data.S.base.metric
      ((z (φ (σ n))).time - 2) ((z (φ (σ n))).time + 1) :=
    (X (φ (σ n))).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
      (fun r hr => h.regular (φ (σ n)) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hK' : IsEvolvingHeatKernel (X (φ (σ n))).data.S.base.metric ((z (φ (σ n))).time - 1)
      ((z (φ (σ n))).time + 1) (X (φ (σ n))).kernel :=
    (X (φ (σ n))).isKernel.restrict_of_collar hgW (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hregW : Icc ((z (φ (σ n))).time - 1) ((z (φ (σ n))).time + 1) ⊆
      (X (φ (σ n))).domain.regular :=
    fun r hr => h.regular (φ (σ n)) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hg' : MetricFamilyLocallySmoothOn (X (φ (σ n))).data.S.base.metric
      ((z (φ (σ n))).time - 1) ((z (φ (σ n))).time + 1) :=
    (X (φ (σ n))).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hregW
  have hSR : ∀ r ∈ Ioo ((z (φ (σ n))).time - 1) ((z (φ (σ n))).time + 1),
      ∀ (q₁ : (X (φ (σ n))).data.M)
      (v : TangentSpace 𝓘(ℝ, E) q₁), -2 * ricciTensor ((X (φ (σ n))).data.S.base.metric r) q₁ v v ≤
        deriv (fun u => ((X (φ (σ n))).data.S.base.metric u).inner q₁ v v) r := by
    intro r hr q₁ v
    have hh := (metricDerivAt (X (φ (σ n))).data.S (X (φ (σ n))).data.isSolution
      ⟨r, hregW (Ioo_subset_Icc_self hr)⟩ q₁ v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hτc : ((Real.toNNReal (ρ ^ 2 / 8) : ℝ≥0) : ℝ) = ρ ^ 2 / 8 :=
    Real.coe_toNNReal _ (by positivity)
  have h12c : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have hsub := kernelParabolicNeighborhood_subset_of_overlap_of_time_bounds hK' hg' hSR
    (xn, (h.limitRow Y hent (φ (σ n))).T + s) (p (φ (σ n)), (z (φ (σ n))).time) A₀ Λ (Real.toNNReal
        (ρ ^ 2 / 8))
    (1 / 2)
    (Real.toNNReal (ρ ^ 2 / 8)) (1 / 2) Λ' (1 / 2) (1 / 2) le_rfl le_rfl
    (by dsimp only; rw [h12c, hτc]; linarith [hs.1, hρ2])
    (by dsimp only; rw [h12c, hτc]; linarith [hs.2, hρ2])
    (by dsimp only; rw [h12c]; linarith)
    ⟨(Q, (h.limitRow Y hent (φ (σ n))).T + s),
      lbv_pstar_transfer (X (φ (σ n))) (X (φ (σ n))).isKernel hK' hQ1
        (by dsimp only; rw [hτc]; linarith [hs.1, hρ2]) (by dsimp only; linarith [hs.2, hρ2])
        (by dsimp only; linarith [hs.2, hρ2]),
      lbv_pstar_transfer (X (φ (σ n))) (X (φ (σ n))).isKernel hK' hQ2
        (by dsimp only; rw [h12c]; linarith) (by dsimp only; linarith)
        (by dsimp only; linarith [hs.2, hρ2])⟩
  have hx1' : (xn, (h.limitRow Y hent (φ (σ n))).T + s) ∈ kernelParabolicNeighborhood hK'
      (xn, (h.limitRow Y hent (φ (σ n))).T + s) A₀ (Real.toNNReal (ρ ^ 2 / 8))
      (Real.toNNReal (ρ ^ 2 / 8)) :=
    lbv_pstar_transfer (X (φ (σ n))) (X (φ (σ n))).isKernel hK' hx1
      (by dsimp only; rw [hτc]; linarith only [hs.1, hρ2])
      (by dsimp only; linarith only [hs.2])
      (by dsimp only; linarith only [hs.2])
  have hmem' : (xn, (h.limitRow Y hent (φ (σ n))).T + s) ∈ kernelParabolicNeighborhood hK'
      (p (φ (σ n)), (z (φ (σ n))).time) Λ' (1 / 2) (1 / 2) := hsub hx1'
  have hmem : (xn, (h.limitRow Y hent (φ (σ n))).T + s) ∈
      kernelParabolicNeighborhood (X (φ (σ n))).isKernel
      (p (φ (σ n)), (z (φ (σ n))).time) Λ' (1 / 2) (1 / 2) :=
    lbv_pstar_transfer (X (φ (σ n))) hK' (X (φ (σ n))).isKernel hmem'
      (by dsimp only; rw [h12c]; linarith only [hks, hst'])
      (by dsimp only; linarith only [htm])
      (by dsimp only; linarith only [hs.2, htm])
  have hT' : (h.limitRow Y hent (φ (σ n))).T + s ∈
      Icc ((z (φ (σ n))).time - 1 / 2) (z (φ (σ n))).time := by
    rw [hT]; constructor <;> linarith only [hs0.1, hs0.2, hεw]
  exact lbv_row_volume (X (φ (σ n))) (h.kernelStart _) (h.start_add _)
    (by linarith only [htm]) (fun r hr => h.regular _ ⟨hr.1, by linarith only [hr.2]⟩)
    (h.entropy _) hT' hρ0 hρ1 hfloor hmem

end RicciFlow.Bamler.Structure
