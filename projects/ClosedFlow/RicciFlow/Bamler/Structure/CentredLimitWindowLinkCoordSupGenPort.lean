/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkTimeLipschitzGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkCoordSupScaleProof
import RicciFlow.Bamler.Structure.CentredWindowRowPoleKernelBoundGenProof

/-! # (κ1b-1b′-Gen) the link coordinate bound at the curvature scale, ported; (κ1b-1-Gen) closed

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX l.6454), used at lines 7127–7131 (`Lem_conv_P_star`); HK paper arXiv:2008.07093v3,
`Cor_P_sub_Pvar`(a). Job J352.

* `centredLimitWindowLinkCoordSupGen'` proves (κ1b-1b′-Gen)
  `CentredLimitWindowLinkCoordSupStatementGen'`
  (`CentredLimitWindowLinkTimeLipschitzGenSplit.lean`), the port of
  `centredLimitWindowLinkCoordSup'` (`CentredLimitWindowLinkCoordSupScaleProof.lean`).
* `centredLimitWindowLinkTimeLipschitzGen` closes (κ1b-1-Gen) with no hypotheses.

## The port

The `P*`-radius input (`n = 4`: `centredChartFamilyPStarRadius`, `CentredPastRows`, base window
`1/2`) is the proved dimension-`n` window form
`centredWindowChartPStarRadiusGen_of_rowBound centredWindowRowPoleKernelBoundGen` at `a = -1`,
whose base window is `W = 1/2 - a = 3/2`. So the overlap containment is taken with the backward
window `W` for the pole `(pₖ, sₖ)` (kernel restricted to `[sₖ - 3/2, sₖ + 1]`, regular since
`δₖ⁻¹ ≥ 100`), and the row bound is the proved window form
`ClosedUnitRicciSource.abs_centredCoord_le_winHEGen` (`Fin (n - 2)`) in place of
`abs_centredCoord_le_pstarHalf`. The scale-`ρ` transport
`closedUnitRicciSourcePStarScaleTransport` is dimension-free and reused unchanged, as are the
bare-`LimitRow` lemmas (glued maps, static floor, forward distortion). Dictionary:
`h.limitRow ↦ h.pastLimitRow`, `(z k).time ↦ s k`, `h.start_add ↦ h.pastStartAdd`,
`h.{pos, le, tendsto, kernelStart, time, entropy} ↦
h.{tol_pos, tol_le, tol_tendsto, kernel_start, pole_after, entropy_lower}`. The private helpers
`wcs_slab`, `wcs_pstar_transfer` are copied as `wcsg_slab`, `wcsg_pstar_transfer`.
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
private theorem wcsg_slab {Y : ℝ} (X : LimitRow.{u} E Y) {t t' : ℝ} (hX : X.shiftStart < t')
    (ht : t < 0) :
    Icc (X.T + t') (X.T + t) ⊆ X.D.carrier ∧ Ioo (X.T + t') (X.T + t) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

/-- `P*` membership does not see the kernel's slab beyond its own time clauses. -/
private theorem wcsg_pstar_transfer (X : ClosedUnitRicciSource.{u} E) {a b c d : ℝ}
    (hK₁ : IsEvolvingHeatKernel X.data.S.base.metric a b X.kernel)
    (hK₂ : IsEvolvingHeatKernel X.data.S.base.metric c d X.kernel)
    {x₀ w : X.data.M × ℝ} {A Tm Tp : ℝ≥0}
    (hw : w ∈ kernelParabolicNeighborhood hK₁ x₀ A Tm Tp) (hc : c ≤ x₀.2 - Tm)
    (hd : x₀.2 ≤ d) (hwd : w.2 ≤ d) :
    w ∈ kernelParabolicNeighborhood hK₂ x₀ A Tm Tp := by
  obtain ⟨_, _, h3, _, h5, h6⟩ := hw
  exact ⟨hc, hd, h3, hwd, h5, h6⟩

/-- **The row step of (κ1b-1b′-Gen).** On one row with the splitting data at `(p, s₀)`: if
`r_Rm(xₙ, T') ≥ ρ` at `T' = s₀ + 1/2 + τ`, `τ ∈ [-5/8, -1/2]`, the point `Q` with
`d_{T'}(xₙ, Q) ≤ ρ/4` lies in `P*(p, s₀; Λ, W, 1/2)` (`W = 3/2`), and `δ⁻¹` is large for
`Λ' = 2 A₀ + Λ`, then `|Yₐ(t, x')| ≤ C(A, W) (1 + Λ')` on the cylinder
`d_{T'}(xₙ, x') ≤ ρ/4`, `t ∈ [T' - ρ²/8, T']`: the scale-`ρ` transport puts `Q` and `(x', t)` into
`P*(xₙ, T'; A₀, ρ²/8, ρ²/8)`, the overlap containment (kernel on `[s₀ - 3/2, s₀ + 1]`) into
`P*(p, s₀; Λ', W, 1/2)`, where `abs_centredCoord_le_winHEGen` applies. -/
private theorem wcsg_row_bound [NeZero (Module.finrank ℝ E)] {d : ℕ} (A₀ : ℝ≥0)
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
    {τ ρ t : ℝ} {xn Q x' : X.data.M} (hτ : τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2)) (hρ0 : 0 < ρ)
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
      wcsg_pstar_transfer X X.isKernel hK' hQ1
        (by dsimp only; rw [hτc]; linarith [hτ.1, hρ2]) (by dsimp only; linarith [hτ.2, hρ2])
        (by dsimp only; linarith [hτ.2, hρ2]),
      wcsg_pstar_transfer X X.isKernel hK' hQ2
        (by dsimp only; rw [eW]) (by dsimp only; linarith)
        (by dsimp only; linarith [hτ.2, hρ2])⟩
  have hmem : (x', t) ∈ kernelParabolicNeighborhood X.isKernel (p, s₀) (2 * A₀ + Λ) W (1 / 2) :=
    wcsg_pstar_transfer X hK' X.isKernel
      (hsub (wcsg_pstar_transfer X X.isKernel hK' hx1
        (by dsimp only; rw [hτc]; linarith [hτ.1, hρ2]) (by dsimp only; linarith [hτ.2, hρ2])
        (by dsimp only; linarith [ht.2, hτ.2])))
      (by dsimp only; rw [eW]; linarith) (by dsimp only; linarith)
      (by dsimp only; linarith [ht.2, hτ.2])
  exact X.abs_centredCoord_le_winHEGen hδ hδ1 hδΛ hreg hks htm hsm hheat hN hY a hmem

/-- **(κ1b-1b′-Gen), proved** (port of `centredLimitWindowLinkCoordSup'`; see the module
docstring). -/
theorem centredLimitWindowLinkCoordSupGen' (n : ℕ) :
    CentredLimitWindowLinkCoordSupStatementGen'.{u} E n := by
  intro _ _ hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim _ κ hκ c₀ q₀ hq₀ hc₀d hc₀t _ κ' hκ'
    c q hq yinf _ hint _ _ _ _ _ _ _ Lc hreach ψ hψ yS _ _ _ Φ _ _ _ _ x q' hl ρ hρ0 hρ1 hρev a
  obtain ⟨A₀, hA₀⟩ := closedUnitRicciSourcePStarScaleTransport (E := E)
  obtain ⟨c', b, h₁, h₂, hI', h12, h58⟩ := hl
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hR : R.times = Iic 0 := hlim.2.1
  -- the link interval is interior to the chart times (as in (κ1a))
  have hreg12 : R.flow.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
    c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have ho12 : (-1 / 2 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-1 / 2, h₁⟩) (h12 ▸ hreg12)
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-5 / 8, h₂⟩)
      (h58 ▸ ((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart).2)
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
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.pastLimitRow Y hent) htol φ R C
    hlim (-1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim (-1) N
        hlt hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  have hseg : ∀ (τ : ℝ) (hτ : τ ∈ c'.times), τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2) →
      c'.toSpaceTime (b, ⟨τ, hτ⟩) ∈
        limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn hcompat :=
    fun τ hτ hτI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c'.isRegularPoint (b, ⟨τ, hτ⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hτI))))
        (show τ ∈ Ioo (-1) 0 from ⟨by linarith [hτI.1], by linarith [hτI.2]⟩)
  -- the compact link segment and its `P*` radius (window `a = -1`, base window `3/2`)
  set Tt : Set c'.times := Subtype.val ⁻¹' Icc (-5 / 8 : ℝ) (-1 / 2) with hTt
  have hTc : IsCompact Tt := by
    rw [Subtype.isCompact_iff, hTt, Subtype.image_preimage_coe, inter_eq_right.2 hIcc]
    exact isCompact_Icc
  set Sg : Set R.flow.SpaceTime := c'.toSpaceTime '' ({b} ×ˢ Tt) with hSg
  have hSc : IsCompact Sg :=
    (isCompact_singleton.prod hTc).image c'.isOpenEmbedding_toSpaceTime.continuous
  have hSseg : Sg ⊆ limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn hcompat := by
    rintro _ ⟨⟨b', τ⟩, ⟨hb', hτ⟩, rfl⟩
    rw [mem_singleton_iff] at hb'
    subst hb'
    exact hseg τ τ.2 hτ
  obtain ⟨Λ, hΛ⟩ := centredWindowChartPStarRadiusGen_of_rowBound
    centredWindowRowPoleKernelBoundGen hdim hn2 h Y hent hlim (by norm_num) hS Dg Sg hSc hSseg
  set W : ℝ≥0 := Real.toNNReal (1 / 2 - -1) with hW
  have eW : (W : ℝ) = 3 / 2 := by
    rw [hW, Real.coe_toNNReal _ (by norm_num)]
    norm_num
  -- the reach along `σ = κ ∘ κ' ∘ ψ`
  set σ : ℕ → ℕ := κ ∘ κ' ∘ ψ with hσdef
  have hσ : StrictMono σ := hκ.comp (hκ'.comp hψ)
  have hconv : CentredLimitPointsConverge C σ (fun _ => -5 / 8)
      (fun k => Lc.chart (σ k) x) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩)) := by
    rw [h58]
    exact (hreach x).comp hψ
  have h1 := limitRowConvergeImageClose htol hlim hlt Dg
    (hseg (-5 / 8) h₂ ⟨le_rfl, by norm_num⟩) hσ hconv
  -- the floor along the static points `Pₖ = Dg.map k (c'(b, -1/2))`
  obtain ⟨ρP, hρP, hflP⟩ := limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic Y
    (h.pastLimitRow Y hent) htol φ R C hlim (-1) N hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c' b (-1 / 2) (-5 / 8) h₁ h₂ (by norm_num) hint' hseg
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
  have hst := limitRowImageWorldlineStatic (E := E) Y (h.pastLimitRow Y hent) htol φ R C hlim
    (-1) N hlt hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c' b (-1 / 2) (-5 / 8)
    h₁ h₂ (by norm_num) hint' hseg (e₀ / 2) (half_pos he₀0)
  -- `δ` eventually small for the window bound with `Λ' = 2 A₀ + Λ`
  have hpos : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tol_tendsto, Eventually.of_forall h.tol_pos⟩
  have hδev : ∀ᶠ i in atTop, 2 * (4 * (pstarLinKappa (Module.finrank ℝ E) *
      (1 + ((2 * A₀ + Λ : ℝ≥0) : ℝ)) ^ 2) * ((W : ℝ) + 1) + W + 2) ≤ (δ i)⁻¹ :=
    hpos.inv_tendsto_nhdsGT_zero.eventually (eventually_ge_atTop _)
  have hσt := hσ.tendsto_atTop
  have hφσ : Tendsto (fun k => φ (σ k)) atTop atTop := hlim.1.tendsto_atTop.comp hσt
  refine ⟨winHEConstant (Module.finrank ℝ E) A W * (1 + ((2 * A₀ + Λ : ℝ≥0) : ℝ)), ?_⟩
  filter_upwards [hσt.eventually (eventually_ge_atTop N), hσt.eventually hflP,
    hσt.eventually hst, h1 (e₀ / 2) (half_pos he₀0), hσt.eventually hΛ, hφσ.eventually hδev,
    hρev] with k hkN hkfl hkst hkx hkΛ hkδ hkρ τ hτ t ht x' hx'
  set Xr := h.pastLimitRow Y hent (φ (σ k)) with hXr
  have hXa : Xr.shiftStart < -1 := by
    have hh := hlt (σ k - N)
    rwa [Nat.sub_add_cancel hkN] at hh
  set P := Dg.map (σ k) (c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩)) with hP
  set xn := Lc.chart (σ k) x with hxn
  set Q := Dg.map (σ k) (c'.toSpaceTime (b, ⟨τ, hIcc hτ⟩)) with hQ
  -- closeness at `-5/8`
  have hc58 := hkst (-5 / 8) h₂ ⟨le_rfl, by norm_num⟩
  have hx58 : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8))
      (Dg.map (σ k) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) xn < ENNReal.ofReal (e₀ / 2) := hkx
  have hPx : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn <
      ENNReal.ofReal e₀ := by
    calc riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn
        ≤ riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P
            (Dg.map (σ k) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) +
          riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8))
            (Dg.map (σ k) (c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩))) xn :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (e₀ / 2) + ENNReal.ofReal (e₀ / 2) := by
          refine ENNReal.add_lt_add ?_ hx58
          rw [riemannianEDistOf_comm]
          exact hc58
      _ = ENNReal.ofReal e₀ := by
          rw [← ENNReal.ofReal_add (half_pos he₀0).le (half_pos he₀0).le, add_halves]
  -- forward static distortion up to `T + τ`
  obtain ⟨hslab, hregs⟩ := wcsg_slab Xr (t := τ) (t' := -5 / 8) (by linarith)
    (by linarith [hτ.2])
  have hfl' : ∀ s' ∈ Icc (Xr.T + -5 / 8) (Xr.T + τ),
      ENNReal.ofReal ρP ≤ curvatureRadius Xr.S P s' := by
    intro s' hs'
    have hh := hkfl (s' - Xr.T) ⟨by linarith [hs'.1], by linarith [hs'.2, hτ.2]⟩
    rwa [show Xr.T + (s' - Xr.T) = s' by ring] at hh
  have hba : Xr.T + τ - (Xr.T + -5 / 8) = τ + 5 / 8 := by ring
  have hexp : Real.exp (-(Kc * (1 / 8))) ≤ Real.exp (-(Kc * (τ + 5 / 8))) :=
    Real.exp_le_exp.2 (by nlinarith [hτ.2])
  have hy : riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn <
      ENNReal.ofReal (ρP / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρP ^ 2 *
        (Xr.T + τ - (Xr.T + -5 / 8))))) := by
    rw [hba]
    refine hPx.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_))
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hd := staticDistortionFwd_of_curvatureRadius_floor Xr.S Xr.isSolutionOn hρP
    (by linarith [hτ.1]) hslab hregs P xn hfl' hy
  rw [hba] at hd
  have hEs : Real.exp (Kc * (τ + 5 / 8)) ≤ Lf :=
    Real.exp_le_exp.2 (by nlinarith [hτ.2])
  have hdist : riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P xn < ENNReal.ofReal ε := by
    refine hd.trans_lt ?_
    calc ENNReal.ofReal (Real.exp (Kc * (τ + 5 / 8))) *
          riemannianEDistOf (Xr.S.base.metric (Xr.T + -5 / 8)) P xn
        < ENNReal.ofReal (Real.exp (Kc * (τ + 5 / 8))) * ENNReal.ofReal (ε / Lf) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top (hPx.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      _ ≤ ENNReal.ofReal Lf * ENNReal.ofReal (ε / Lf) := by gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul hLf0.le]
          congr 1
          field_simp
  -- `d(xₙ, Qₙ,τ) ≤ ρ/4`
  have hQP := hkst τ (hIcc hτ) hτ
  have hxQ : riemannianEDistOf ((X (φ (σ k))).data.S.base.metric (Xr.T + τ)) xn Q ≤
      ENNReal.ofReal (ρ / 4) := by
    have h2 : riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) xn Q <
        ENNReal.ofReal ε + ENNReal.ofReal ε := by
      calc riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) xn Q
          ≤ riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) xn P +
            riemannianEDistOf (Xr.S.base.metric (Xr.T + τ)) P Q :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal ε + ENNReal.ofReal ε := by
            refine ENNReal.add_lt_add ?_ ?_
            · rw [riemannianEDistOf_comm]
              exact hdist
            · rw [riemannianEDistOf_comm]
              exact hQP.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    rw [← ENNReal.ofReal_add hε0.le hε0.le, show ε + ε = ρ / 4 by rw [hε]; ring] at h2
    exact h2.le
  have hQ2 := hkΛ (c'.toSpaceTime (b, ⟨τ, hIcc hτ⟩)) ⟨(b, ⟨τ, hIcc hτ⟩), ⟨rfl, hτ⟩, rfl⟩
  -- the row step at `T' = Tₖ + τ`
  have hfin := wcsg_row_bound A₀ hA₀ (X (φ (σ k))) (h.tol_pos _) (h.tol_le _) eW hkδ
    (h.regular _) (h.kernel_start _) (h.pastStartAdd _) (h.pole_after _) (h.smooth _)
    (h.heat _) (h.entropy_lower _) (h.split _) hτ hρ0 hρ1 ht (hkρ τ hτ) hxQ hx' hQ2 a
  exact hfin

/-- **(κ1b-1-Gen), closed**: `centredLimitWindowLinkTimeLipschitzGen_of_coordSup'` over the
proved (κ1b-1b′-Gen). -/
theorem centredLimitWindowLinkTimeLipschitzGen (n : ℕ) :
    CentredLimitWindowLinkTimeLipschitzStatementGen.{u} E n :=
  centredLimitWindowLinkTimeLipschitzGen_of_coordSup' (centredLimitWindowLinkCoordSupGen' n)

end RicciFlow.Bamler.Structure
