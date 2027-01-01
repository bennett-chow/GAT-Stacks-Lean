/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowTimeLinkRowLipschitzGenPort
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkCoordSupGenPort

/-! # (L-b-Gen) the worldline row coordinate bound, proved; (SR-3-Gen) closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX l.6454), used at line 7131 (`Lem_conv_P_star`); HK paper arXiv:2008.07093v3,
`Cor_P_sub_Pvar`(a). Job J411.

* `centredWindowTimeLinkRowCoordSupGen` proves (L-b-Gen)
  `CentredWindowTimeLinkRowCoordSupStatementGen`
  (`CentredWindowTimeLinkRowLipschitzGenPort.lean`), the port of the proved
  `centredLimitWindowLinkCoordSupGen'` (`CentredLimitWindowLinkCoordSupGenPort.lean`).
* `centredWindowTimeLinkWorldlineRowLipschitzGen` closes (TL-b2-Gen) and `centredWindowTimeLinkGen`
  closes (SR-3-Gen) `CentredWindowTimeLinkStatementGen` with no hypotheses.

## The port

The link segment `c'(b, [-5/8, -1/2])` becomes the worldline segment `c''(b, [τ₀, -1/2])`; it is
interior to the chart times (as in (L-a)) and lies in the regular star of the glued maps `Dg` on the
window `(-1, 0)` since `τ₀ > t > -3/4`. So the dimension-`n` window radius
`centredWindowChartPStarRadiusGen_of_rowBound centredWindowRowPoleKernelBoundGen` at `a = -1` puts
`Qⱼ,σ = Dg.map j (c''(b, σ))` into one `P*(pⱼ, sⱼ; Λ, 3/2, 1/2)`. The reach at `-5/8` is replaced by
the binder convergence of `xⱼ` at `τ`, and the forward static distortion runs from `Tⱼ + τ` to
`Tⱼ + σ` (span `≤ 1/4`) as in (L-a), giving `d(xⱼ, Qⱼ,σ) ≤ ρ/4` at `Tⱼ + σ`. The row step is the
private `wcsg_row_bound` with `τ ∈ [-5/8, -1/2]` relaxed to `σ ∈ [-3/4, -1/2]` (all its time
conditions still hold), copied as `wtlc_row_bound`; the other private helpers are copied with the
prefix `wtlc_`. The constant `winHEConstant n A (3/2) (1 + 2A₀ + Λ)` is independent of `a`, `τ`
and `σ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The slab `[T + t', T + t]` of a row whose translated slab starts before `t' ≤ t < 0`. -/
private theorem wtlc_slab {Y : ℝ} (X : LimitRow.{u} E Y) {t t' : ℝ} (hX : X.shiftStart < t')
    (ht : t < 0) :
    Icc (X.T + t') (X.T + t) ⊆ X.D.carrier ∧ Ioo (X.T + t') (X.T + t) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

/-- `P*` membership does not see the kernel's slab beyond its own time clauses. -/
private theorem wtlc_pstar_transfer (X : ClosedUnitRicciSource.{u} E) {a b c d : ℝ}
    (hK₁ : IsEvolvingHeatKernel X.data.S.base.metric a b X.kernel)
    (hK₂ : IsEvolvingHeatKernel X.data.S.base.metric c d X.kernel)
    {x₀ w : X.data.M × ℝ} {A Tm Tp : ℝ≥0}
    (hw : w ∈ kernelParabolicNeighborhood hK₁ x₀ A Tm Tp) (hc : c ≤ x₀.2 - Tm)
    (hd : x₀.2 ≤ d) (hwd : w.2 ≤ d) :
    w ∈ kernelParabolicNeighborhood hK₂ x₀ A Tm Tp := by
  obtain ⟨_, _, h3, _, h5, h6⟩ := hw
  exact ⟨hc, hd, h3, hwd, h5, h6⟩

/-- **The row step of (L-b-Gen)** (`wcsg_row_bound` with `τ ∈ [-5/8, -1/2]` relaxed to
`τ ∈ [-3/4, -1/2]`). On one row with the splitting data at `(p, s₀)`: if `r_Rm(xₙ, T') ≥ ρ` at
`T' = s₀ + 1/2 + τ`, the point `Q` with `d_{T'}(xₙ, Q) ≤ ρ/4` lies in `P*(p, s₀; Λ, W, 1/2)`
(`W = 3/2`), and `δ⁻¹` is large for `Λ' = 2 A₀ + Λ`, then `|Yₐ(t, x')| ≤ C(A, W) (1 + Λ')` on the
cylinder `d_{T'}(xₙ, x') ≤ ρ/4`, `t ∈ [T' - ρ²/8, T']`. -/
private theorem wtlc_row_bound [NeZero (Module.finrank ℝ E)] {d : ℕ} (A₀ : ℝ≥0)
    (hA₀ : ∀ (X : ClosedUnitRicciSource.{u} E) (T ρ t : ℝ) (x x' : X.data.M),
      X.kernelStart ≤ T - 1 → T + 1 ≤ X.time → Icc (T - 1) (T + 1) ⊆ X.domain.regular →
      0 < ρ → ρ ≤ 1 → ENNReal.ofReal ρ ≤ curvatureRadius X.data.S x T →
      riemannianEDistOf (X.data.S.base.metric T) x x' ≤ ENNReal.ofReal (ρ / 4) →
      t ∈ Icc (T - ρ ^ 2 / 8) T →
      (x', t) ∈ kernelParabolicNeighborhood X.isKernel (x, T) A₀ (Real.toNNReal (ρ ^ 2 / 8))
        (Real.toNNReal (ρ ^ 2 / 8)))
    (X : ClosedUnitRicciSource.{u} E) {A δ s₀ : ℝ} {p : X.data.M}
    {y : Fin d → ℝ → X.data.M → ℝ} {B : Matrix (Fin d) (Fin d) ℝ} {Λ W : ℝ≥0}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (eW : (W : ℝ) = 3 / 2)
    (hδΛ : 2 * (4 * (pstarLinKappa (Module.finrank ℝ E) * (1 + ((2 * A₀ + Λ : ℝ≥0) : ℝ)) ^ 2) *
      ((W : ℝ) + 1) + W + 2) ≤ δ⁻¹)
    (hreg : Icc (splittingStart s₀ δ 1) (s₀ + 100) ⊆ X.domain.regular)
    (hks : X.kernelStart ≤ splittingStart s₀ δ 1) (hst' : splittingStart s₀ δ 1 + 100 ≤ s₀)
    (htm : s₀ + 100 ≤ X.time)
    (hsm : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
      (Icc (splittingStart s₀ δ 1) (s₀ + 1) ×ˢ univ))
    (hheat : ∀ j, ∀ s ∈ Icc (splittingStart s₀ δ 1) (s₀ + 1), ∀ x,
      HasDerivWithinAt (fun s => y j s x)
        (sliceLaplacian X.data.S.base.metric s (y j s) x)
        (Icc (splittingStart s₀ δ 1) (s₀ + 1)) s)
    (hN : -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart s₀ δ 1) s₀ p)
    (hY : IsStrongSplittingMap X.data.S.base.metric X.kernel s₀ δ 1 p
      (splittingLinearAction B (poleShiftedCoordinates y s₀ p)))
    {τ ρ t : ℝ} {xn Q x' : X.data.M} (hτ : τ ∈ Icc (-3 / 4 : ℝ) (-1 / 2)) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) (ht : t ∈ Icc (s₀ + 1 / 2 + τ - ρ ^ 2 / 8) (s₀ + 1 / 2 + τ))
    (hfloor : ENNReal.ofReal ρ ≤ curvatureRadius X.data.S xn (s₀ + 1 / 2 + τ))
    (hxQ : riemannianEDistOf (X.data.S.base.metric (s₀ + 1 / 2 + τ)) xn Q ≤
      ENNReal.ofReal (ρ / 4))
    (hx' : riemannianEDistOf (X.data.S.base.metric (s₀ + 1 / 2 + τ)) xn x' ≤
      ENNReal.ofReal (ρ / 4))
    (hQ2 : (Q, s₀ + 1 / 2 + τ) ∈ kernelParabolicNeighborhood X.isKernel (p, s₀) Λ W (1 / 2))
    (a : Fin d) :
    |splittingLinearAction B (poleShiftedCoordinates y s₀ p) a t x'| ≤
      winHEConstant (Module.finrank ℝ E) A W * (1 + ((2 * A₀ + Λ : ℝ≥0) : ℝ)) := by
  have hreg' : Icc (s₀ + 1 / 2 + τ - 1) (s₀ + 1 / 2 + τ + 1) ⊆ X.domain.regular :=
    fun r hr => hreg ⟨by linarith [hr.1, hτ.1], by linarith [hr.2, hτ.2]⟩
  have ha' : X.kernelStart ≤ s₀ + 1 / 2 + τ - 1 := by linarith [hτ.1]
  have hb' : s₀ + 1 / 2 + τ + 1 ≤ X.time := by linarith [hτ.2]
  have hQ1 := hA₀ X (s₀ + 1 / 2 + τ) ρ (s₀ + 1 / 2 + τ) xn Q ha' hb' hreg' hρ0 hρ1 hfloor hxQ
    ⟨by nlinarith, le_rfl⟩
  have hx1 := hA₀ X (s₀ + 1 / 2 + τ) ρ t xn x' ha' hb' hreg' hρ0 hρ1 hfloor hx' ht
  -- the kernel on the regular slab `[s₀ - 3/2, s₀ + 1]`
  have hgW : MetricFamilyLocallySmoothOn X.data.S.base.metric (s₀ - 5 / 2) (s₀ + 1) :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
      (fun r hr => hreg ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hK' : IsEvolvingHeatKernel X.data.S.base.metric (s₀ - 3 / 2) (s₀ + 1) X.kernel :=
    X.isKernel.restrict_of_collar hgW (by linarith) (by linarith) (by linarith) (by linarith)
  have hregW : Icc (s₀ - 3 / 2) (s₀ + 1) ⊆ X.domain.regular :=
    fun r hr => hreg ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hg' : MetricFamilyLocallySmoothOn X.data.S.base.metric (s₀ - 3 / 2) (s₀ + 1) :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hregW
  have hSR : ∀ r ∈ Ioo (s₀ - 3 / 2) (s₀ + 1), ∀ (q₁ : X.data.M) (v : TangentSpace 𝓘(ℝ, E) q₁),
      -2 * ricciTensor (X.data.S.base.metric r) q₁ v v ≤
        deriv (fun u => (X.data.S.base.metric u).inner q₁ v v) r := by
    intro r hr q₁ v
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨r, hregW (Ioo_subset_Icc_self hr)⟩ q₁ v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hτc : ((Real.toNNReal (ρ ^ 2 / 8) : ℝ≥0) : ℝ) = ρ ^ 2 / 8 :=
    Real.coe_toNNReal _ (by positivity)
  have h12c : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have hsub := kernelParabolicNeighborhood_subset_of_overlap_of_time_bounds hK' hg' hSR
    (xn, s₀ + 1 / 2 + τ) (p, s₀) A₀ Λ (Real.toNNReal (ρ ^ 2 / 8)) W
    (Real.toNNReal (ρ ^ 2 / 8)) (1 / 2) (2 * A₀ + Λ) W (1 / 2) le_rfl le_rfl
    (by dsimp only; rw [eW, hτc]; linarith [hτ.1, hρ2])
    (by dsimp only; rw [h12c, hτc]; linarith [hτ.2, hρ2])
    (by dsimp only; rw [eW])
    ⟨(Q, s₀ + 1 / 2 + τ),
      wtlc_pstar_transfer X X.isKernel hK' hQ1
        (by dsimp only; rw [hτc]; linarith [hτ.1, hρ2]) (by dsimp only; linarith [hτ.2, hρ2])
        (by dsimp only; linarith [hτ.2, hρ2]),
      wtlc_pstar_transfer X X.isKernel hK' hQ2
        (by dsimp only; rw [eW]) (by dsimp only; linarith)
        (by dsimp only; linarith [hτ.2, hρ2])⟩
  have hmem : (x', t) ∈ kernelParabolicNeighborhood X.isKernel (p, s₀) (2 * A₀ + Λ) W (1 / 2) :=
    wtlc_pstar_transfer X hK' X.isKernel
      (hsub (wtlc_pstar_transfer X X.isKernel hK' hx1
        (by dsimp only; rw [hτc]; linarith [hτ.1, hρ2]) (by dsimp only; linarith [hτ.2, hρ2])
        (by dsimp only; linarith [ht.2, hτ.2])))
      (by dsimp only; rw [eW]; linarith) (by dsimp only; linarith)
      (by dsimp only; linarith [ht.2, hτ.2])
  exact X.abs_centredCoord_le_winHEGen hδ hδ1 hδΛ hreg hks htm hsm hheat hN hY a hmem

/-- **(L-b-Gen), proved** (port of `centredLimitWindowLinkCoordSupGen'`; see the module
docstring). -/
theorem centredWindowTimeLinkRowCoordSupGen (n : ℕ) :
    CentredWindowTimeLinkRowCoordSupStatementGen.{u} E n := by
  intro _ _ hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim _ κ hκ c₀ q₀ hq₀ hc₀d hc₀t _ κ' hκ'
    c q hq yinf _ hint _ _ _ _ _ _ _ Lc _ ψ hψ yS _ _ _ ξ hξ u' Ψ _ _ q' c'' b t _ h₁ htw hIcc hend
    τ₀ hτ₀ xs _ hxτ ρ hρ0 hρ1 hρev
  obtain ⟨A₀, hA₀⟩ := closedUnitRicciSourcePStarScaleTransport (E := E)
  have hσ : StrictMono ((κ ∘ κ' ∘ ψ) ∘ ξ) := (hκ.comp (hκ'.comp hψ)).comp hξ
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hR : R.times = Iic 0 := hlim.2.1
  -- the segment `[τ₀, -1/2]` is interior to the chart times (as in (L-a))
  have hreg12 : R.flow.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
    c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have ho12 : (-1 / 2 : ℝ) ∈ c''.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c'' (b, ⟨-1 / 2, h₁⟩) (hend ▸ hreg12)
  have hO : Ioo t (-1 / 2) ⊆ c''.openTimes :=
    regularChart_Ioo_subset_openTimes c'' (Ioo_subset_Icc_self.trans hIcc)
  have hIcc0 : Icc τ₀ (-1 / 2) ⊆ c''.times := (Icc_subset_Icc hτ₀.1.le le_rfl).trans hIcc
  have h₂ : τ₀ ∈ c''.times := hIcc0 ⟨le_rfl, hτ₀.2.le⟩
  have hint' : Icc τ₀ (-1 / 2) ⊆ interior c''.times := by
    intro r hr
    have hRt : R.times ∈ 𝓝 r := by
      rw [hR]
      exact Iic_mem_nhds (by linarith [hr.2])
    have hot : r ∈ c''.openTimes := by
      rcases eq_or_lt_of_le hr.2 with e2 | e2
      · exact e2 ▸ ho12
      · exact hO ⟨by linarith [hr.1, hτ₀.1], e2⟩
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
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.pastLimitRow Y hent) htol φ R C
    hlim (-1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim (-1) N
        hlt hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  have hstar : ∀ (r : ℝ) (hr : r ∈ c''.times), r ∈ Icc τ₀ (-1 / 2) →
      c''.toSpaceTime (b, ⟨r, hr⟩) ∈
        limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn hcompat :=
    fun r hr hrI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c''.isRegularPoint (b, ⟨r, hr⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hrI))))
        (show r ∈ Ioo (-1) 0 from
          ⟨by linarith [hrI.1, hτ₀.1, htw.1], by linarith [hrI.2]⟩)
  -- the compact segment and its `P*` radius (window `a = -1`, base window `3/2`)
  set Tt : Set c''.times := Subtype.val ⁻¹' Icc τ₀ (-1 / 2) with hTt
  have hTc : IsCompact Tt := by
    rw [Subtype.isCompact_iff, hTt, Subtype.image_preimage_coe, inter_eq_right.2 hIcc0]
    exact isCompact_Icc
  set Sg : Set R.flow.SpaceTime := c''.toSpaceTime '' ({b} ×ˢ Tt) with hSg
  have hSc : IsCompact Sg :=
    (isCompact_singleton.prod hTc).image c''.isOpenEmbedding_toSpaceTime.continuous
  have hSseg : Sg ⊆ limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn hcompat := by
    rintro _ ⟨⟨b', τ⟩, ⟨hb', hτ⟩, rfl⟩
    rw [mem_singleton_iff] at hb'
    subst hb'
    exact hstar τ τ.2 hτ
  obtain ⟨Λ, hΛ⟩ := centredWindowChartPStarRadiusGen_of_rowBound
    centredWindowRowPoleKernelBoundGen hdim hn2 h Y hent hlim (by norm_num) hS Dg Sg hSc hSseg
  set W : ℝ≥0 := Real.toNNReal (1 / 2 - -1) with hW
  have eW : (W : ℝ) = 3 / 2 := by
    rw [hW, Real.coe_toNNReal _ (by norm_num)]
    norm_num
  -- the floor along the static points `Pₖ = Dg.map k (c''(b, -1/2))`
  obtain ⟨ρP, hρP, hflP⟩ := limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic Y
    (h.pastLimitRow Y hent) htol φ R C hlim (-1) N hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c'' b (-1 / 2) τ₀ h₁ h₂ hτ₀.2.le hint' hstar
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρP ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set Lf : ℝ := Real.exp (Kc * (1 / 4)) with hLf
  have hLf0 : 0 < Lf := Real.exp_pos _
  have hLf1 : 1 ≤ Lf := Real.one_le_exp (by positivity)
  set R₀ : ℝ := ρP / 4 * Real.exp (-(Kc * (1 / 4))) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  set ε : ℝ := ρ / 8 with hε
  have hε0 : 0 < ε := by positivity
  set e₀ : ℝ := min R₀ (ε / Lf) with he₀
  have he₀0 : 0 < e₀ := lt_min hR₀0 (by positivity)
  have he₀ε : e₀ ≤ ε := (min_le_right _ _).trans (div_le_self hε0.le hLf1)
  have hst := limitRowImageWorldlineStatic (E := E) Y (h.pastLimitRow Y hent) htol φ R C hlim
    (-1) N hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c'' b (-1 / 2) τ₀
    h₁ h₂ hτ₀.2.le hint' hstar (e₀ / 2) (half_pos he₀0)
  -- `δ` eventually small for the window bound with `Λ' = 2 A₀ + Λ`
  have hpos : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tol_tendsto, Eventually.of_forall h.tol_pos⟩
  have hδev : ∀ᶠ i in atTop, 2 * (4 * (pstarLinKappa (Module.finrank ℝ E) *
      (1 + ((2 * A₀ + Λ : ℝ≥0) : ℝ)) ^ 2) * ((W : ℝ) + 1) + W + 2) ≤ (δ i)⁻¹ :=
    hpos.inv_tendsto_nhdsGT_zero.eventually (eventually_ge_atTop _)
  have hσt := hσ.tendsto_atTop
  have hφσ : Tendsto (fun k => φ (((κ ∘ κ' ∘ ψ) ∘ ξ) k)) atTop atTop :=
    hlim.1.tendsto_atTop.comp hσt
  refine ⟨winHEConstant (Module.finrank ℝ E) A W * (1 + ((2 * A₀ + Λ : ℝ≥0) : ℝ)),
    fun a τ hτ => ?_⟩
  have hτm : τ ∈ c''.times := hIcc0 ⟨hτ.1.le, hτ.2.le⟩
  have hτI : τ ∈ Icc τ₀ (-1 / 2) := ⟨hτ.1.le, hτ.2.le⟩
  have hτ1 : -3 / 4 < τ := by linarith [htw.1, hτ₀.1, hτ.1]
  have h1 := limitRowConvergeImageClose htol hlim hlt Dg (hstar τ hτm hτI) hσ (hxτ τ hτm hτ)
  filter_upwards [hσt.eventually (eventually_ge_atTop N), hσt.eventually hflP,
    hσt.eventually hst, h1 (e₀ / 2) (half_pos he₀0), hσt.eventually hΛ, hφσ.eventually hδev,
    hρev τ hτ] with k hkN hkfl hkst hkx hkΛ hkδ hkρ σ' hσ' t' ht' x' hx'
  set Xr := (h.pastLimitRow Y hent) (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) k)) with hXr
  have hXa : Xr.shiftStart < -1 := by
    have hh := hlt (((κ ∘ κ' ∘ ψ) ∘ ξ) k - N)
    rwa [Nat.sub_add_cancel hkN] at hh
  have hσ'I : σ' ∈ Icc τ₀ (-1 / 2) := ⟨by linarith [hσ'.1, hτ.1], hσ'.2⟩
  set P := Dg.map (((κ ∘ κ' ∘ ψ) ∘ ξ) k) (c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩)) with hP
  set xn := xs k with hxn
  set Q := Dg.map (((κ ∘ κ' ∘ ψ) ∘ ξ) k) (c''.toSpaceTime (b, ⟨σ', hIcc0 hσ'I⟩)) with hQ
  -- closeness at `τ`
  have hcτ := hkst τ hτm hτI
  have hxτ' : riemannianEDistOf (Xr.S.base.metric (Xr.T + τ))
      (Dg.map (((κ ∘ κ' ∘ ψ) ∘ ξ) k) (c''.toSpaceTime (b, ⟨τ, hτm⟩))) xn <
        ENNReal.ofReal (e₀ / 2) := hkx
  have hPx : riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P xn < ENNReal.ofReal e₀ := by
    calc riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P xn
        ≤ riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P
            (Dg.map (((κ ∘ κ' ∘ ψ) ∘ ξ) k) (c''.toSpaceTime (b, ⟨τ, hτm⟩))) +
          riemannianEDistOf (Xr.S.base.metric (Xr.T + τ))
            (Dg.map (((κ ∘ κ' ∘ ψ) ∘ ξ) k) (c''.toSpaceTime (b, ⟨τ, hτm⟩))) xn :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (e₀ / 2) + ENNReal.ofReal (e₀ / 2) := by
          refine ENNReal.add_lt_add ?_ hxτ'
          rw [riemannianEDistOf_comm]
          exact hcτ
      _ = ENNReal.ofReal e₀ := by
          rw [← ENNReal.ofReal_add (half_pos he₀0).le (half_pos he₀0).le, add_halves]
  -- forward static distortion up to `T + σ'`
  obtain ⟨hslab, hregs⟩ := wtlc_slab Xr (t := σ') (t' := τ) (by linarith)
    (by linarith [hσ'.2])
  have hfl' : ∀ s' ∈ Icc (Xr.T + τ) (Xr.T + σ'),
      ENNReal.ofReal ρP ≤ curvatureRadius Xr.S P s' := by
    intro s' hs'
    have hh := hkfl (s' - Xr.T) ⟨by linarith [hs'.1, hτ.1], by linarith [hs'.2, hσ'.2]⟩
    rwa [show Xr.T + (s' - Xr.T) = s' by ring] at hh
  have hba : Xr.T + σ' - (Xr.T + τ) = σ' - τ := by ring
  have hspan : σ' - τ ≤ 1 / 4 := by linarith [hσ'.2]
  have hspan0 : 0 ≤ σ' - τ := by linarith [hσ'.1]
  have hexp : Real.exp (-(Kc * (1 / 4))) ≤ Real.exp (-(Kc * (σ' - τ))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hy : riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P xn <
      ENNReal.ofReal (ρP / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρP ^ 2 *
        (Xr.T + σ' - (Xr.T + τ))))) := by
    rw [hba]
    refine hPx.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hd := staticDistortionFwd_of_curvatureRadius_floor Xr.S Xr.isSolutionOn hρP
    (by linarith [hσ'.1]) hslab hregs P xn hfl' hy
  rw [hba] at hd
  have hEs : Real.exp (Kc * (σ' - τ)) ≤ Lf :=
    Real.exp_le_exp.2 (by nlinarith)
  have hdist : riemannianEDistOf (Xr.S.base.metric (Xr.T + σ')) P xn < ENNReal.ofReal ε := by
    refine hd.trans_lt ?_
    calc ENNReal.ofReal (Real.exp (Kc * (σ' - τ))) *
          riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P xn
        < ENNReal.ofReal (Real.exp (Kc * (σ' - τ))) * ENNReal.ofReal (ε / Lf) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top (hPx.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      _ ≤ ENNReal.ofReal Lf * ENNReal.ofReal (ε / Lf) := by gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul hLf0.le]
          congr 1
          field_simp
  -- `d(xₙ, Qₙ,σ') ≤ ρ/4`
  have hQP := hkst σ' (hIcc0 hσ'I) hσ'I
  have hxQ : riemannianEDistOf (Xr.S.base.metric (Xr.T + σ')) xn Q ≤
      ENNReal.ofReal (ρ / 4) := by
    have h2 : riemannianEDistOf (Xr.S.base.metric (Xr.T + σ')) xn Q <
        ENNReal.ofReal ε + ENNReal.ofReal ε := by
      calc riemannianEDistOf (Xr.S.base.metric (Xr.T + σ')) xn Q
          ≤ riemannianEDistOf (Xr.S.base.metric (Xr.T + σ')) xn P +
            riemannianEDistOf (Xr.S.base.metric (Xr.T + σ')) P Q :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal ε + ENNReal.ofReal ε := by
            refine ENNReal.add_lt_add ?_ ?_
            · rw [riemannianEDistOf_comm]
              exact hdist
            · rw [riemannianEDistOf_comm]
              exact hQP.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    rw [← ENNReal.ofReal_add hε0.le hε0.le, show ε + ε = ρ / 4 by rw [hε]; ring] at h2
    exact h2.le
  have hQ2 := hkΛ (c''.toSpaceTime (b, ⟨σ', hIcc0 hσ'I⟩))
    ⟨(b, ⟨σ', hIcc0 hσ'I⟩), ⟨rfl, hσ'I⟩, rfl⟩
  -- the row step at `T' = Tₖ + σ'`
  exact wtlc_row_bound A₀ hA₀ (X (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) k))) (h.tol_pos _) (h.tol_le _) eW hkδ
    (h.regular _) (h.kernel_start _) (h.pastStartAdd _) (h.pole_after _) (h.smooth _)
    (h.heat _) (h.entropy_lower _) (h.split _) ⟨by linarith [hσ'.1], hσ'.2⟩ hρ0 hρ1 ht'
    (hkρ σ' hσ') hxQ hx' hQ2 a

/-- **(TL-b2-Gen), closed**: `centredWindowTimeLinkWorldlineRowLipschitzGen_of_coordSup` over the
proved (L-b-Gen). -/
theorem centredWindowTimeLinkWorldlineRowLipschitzGen (n : ℕ) :
    CentredWindowTimeLinkWorldlineRowLipschitzStatementGen.{u} E n :=
  centredWindowTimeLinkWorldlineRowLipschitzGen_of_coordSup (centredWindowTimeLinkRowCoordSupGen n)

/-- **(SR-3-Gen), closed**: `centredWindowTimeLinkGen_of_rowCoordSup` over the proved (L-b-Gen). -/
theorem centredWindowTimeLinkGen (n : ℕ) : CentredWindowTimeLinkStatementGen.{u} E n :=
  centredWindowTimeLinkGen_of_rowCoordSup (centredWindowTimeLinkRowCoordSupGen n)

end RicciFlow.Bamler.Structure
