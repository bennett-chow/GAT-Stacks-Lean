/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWABandSixLeaves

/-! # (BM′): the band membership of the far flat ball with `1 ≤ ρ`, and its split (J646)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199 and l.7262–7277; `eq_qi_def` at `i = ∞`, l.5748; `eq_q_infty_idenitities`, l.5753.

**Why (BM) is replaced.** J624's (BM) `WeakBckwdsDevSlabFarLimitFlatBandStatement` asks, for every
`ρ > 0`, that the flat slice ball `e(B(0, ρ))` lie in a radial band, given only that `e` is flat
on `B(0, ρ)` and that the far-point limit is `q = c(e w∞, s∞)` with `‖w∞‖ < 1`. When `ρ < 1` the
point `w∞` may lie outside `B(0, ρ)`, and then nothing ties `e(B(0, ρ))` to `q`: the flat ball can
sit anywhere in `ℛ_{s∞}`, in particular on the axis. Counterexample (J639): growing flat tori,
`θ = 2π` (the axis is regular), `ρ = 1/2`, `e` an isometric embedding of `B(0, 1/2)` centred at an
axis point (so `q∞ = 0` at `e 0`), and `e(w∞) = q` with `‖w∞‖ = 3/4` (`e` is unconstrained off
`B(0, ρ)`). Every open `V ⊇ e(B̄(0, ρ'))` contains `e 0`, where `q∞ = 0`, so no row band
`q₀ > 0` holds there. With `1 ≤ ρ`, `w∞ ∈ B(0, ρ)` and the `e`-image of the segment from `w∞`
to any `w ∈ B(0, ρ)` is a curve in `ℛ_{s∞}` of `g'_{s∞}`-length `‖w - w∞‖ < ρ + 1`, which is
what the eikonal step needs. J624's glue uses `ρ = 4R + 3 ≥ 3`, so the add-only primed sibling
(BM′) `WeakBckwdsDevSlabFarLimitFlatBandStatement'` (= (BM) with `1 ≤ ρ` in place of `0 < ρ`)
serves every consumer. (BM) implies (BM′) (`weakBckwdsDevSlabFarLimitFlatBand'_of_flatBand`).

**Consumers over (BM′).** `weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival'` (J624's flow-box
glue, (BM′) at `ρ = 4R + 3`), (FP), hKPup, hKPlo′ and the six-leaf closer
`weakBckwdsFlatDevelopmentWA_of_bandSixLeaves'` over hB2, hsv_band, hFS, (BM′), hB3c, (KS-L).

**Split of (BM′)** (`weakBckwdsDevSlabFarLimitFlatBand'_of_children`), over the chart read
`WeakBckwdsDevChartRadialRead` of `q∞` (row radial functions converge along every row sequence
converging within `Cr` to the chart point, and such a sequence exists; so the read is unique):

* **(BM-Q)** `WeakBckwdsDevSlabChartRadialBandStatement`: a continuous chart read `Q` exists,
  and `Q > 0` gives a row band.
* **(BM-L)** `WeakBckwdsDevSlabChartRadialEikonalStatement`: `√Q` is `1`-Lipschitz along a flat
  slice ball (`|∇q∞|² = 4q∞`, l.5753, for `g'_{s∞}` along `e ∘ segment` in `ℛ`, not `d_s`).
* **(BM-F)** `WeakBckwdsDevSlabFarRowRadialFloorStatement`: the row radial function at far
  points is eventually `≥ M` once `∫ d dν ≥ A₁` and `|y| ≤ C` (row Gaussian upper bound).

Guard: no `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, `Lem_tdrrm` (g) statement, SC,
SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo` or `CurvBall` lemma,
`Box216BridgeTransport`, hDevWA, spine box, `d_s|ℛ = d_g`, single-circle link or time-shift
invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open TopologicalSpace (Opens)
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (BM′) -/

variable (E) in
/-- **(BM′) The flat slice ball at a far-point limit lies in a radial band, for `ρ ≥ 1`**
(Bamler III, l.7262–7277 and l.7186–7199; `eq_qi_def` at `i = ∞`, l.5748). J624's (BM)
`WeakBckwdsDevSlabFarLimitFlatBandStatement` with `1 ≤ ρ` in place of `0 < ρ`: then
`‖w∞‖ < 1 ≤ ρ` puts `w∞` in the flat ball. (BM) is false for `ρ < 1` (module docstring).

*Why true.* (BM-F) gives `√q∞(q) ≥ ρ + 2` for `A₁` large; `√q∞` is `1`-Lipschitz along the
`e`-image of segments in `B(0, ρ)` (BM-L), so `q∞ > 0` on `e(B(0, ρ))`; take `V = {q∞ > 0}`,
open, with row bands by (BM-Q). Proved over the three children
(`weakBckwdsDevSlabFarLimitFlatBand'_of_children`). -/
def WeakBckwdsDevSlabFarLimitFlatBandStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C ρ : ℝ, 1 ≤ ρ → ∃ A₁ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₁ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k))) ≤ D') →
    (∀ k j, |y (L.subsequence (ξ k)) j (s₀ k) (z k)| ≤ C) →
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (slim : ℝ) (q : Rl.flow.SpaceTime),
    slim ∈ Icc (-131 : ℝ) (-1) → (q.time : ℝ) = slim →
    Tendsto (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop
      (𝓝 slim) →
    CentredLimitPointsConverge Cr κ
      (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      (fun k => z (κ₀ (κ k))) q →
  ∀ (c : Rl.flow.RegularChart) (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
    (wlim : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hslim : slim ∈ c.times),
    ‖wlim‖ < 1 → LimitChartFlatStaticRegion c e ρ slim slim →
    c.toSpaceTime (e wlim, ⟨slim, hslim⟩) = q →
  ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρ →
    ∃ V : Set c.Carrier, IsOpen V ∧ e '' Metric.closedBall 0 ρ' ⊆ V ∧
      ∀ x ∈ V, ∃ q₀ G : ℝ, 0 < q₀ ∧
        WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j)))
          (c.toSpaceTime (x, ⟨slim, hslim⟩)) q₀ G


/-- **(BM) implies (BM′).** -/
theorem weakBckwdsDevSlabFarLimitFlatBand'_of_flatBand
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL C ρ hρ
  exact hBM n hn h2 Y X D ε y U ψ h t ht L hL C ρ (by linarith)

/-! ## The consumers over (BM′) -/

/-- **(B3) over hsv_band, (b-1′), (BM′) and (B3-c).** J624's
`weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival` verbatim, with (BM′) at `ρ = 4R + 3 ≥ 1`
(`R > 0`) in place of (BM). -/
theorem weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival'
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E)
    (hC : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitFlatRegionStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₀, hA⟩ := weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall' hFS n hdim h2n Y X D ε
    y U ψ hrows t ht L hL C R hR
  obtain ⟨A₁, hA₁⟩ := hBM n hdim h2n Y X D ε y U ψ hrows t ht L hL C (4 * R + 3) (by linarith)
  refine ⟨max A₀ A₁, fun D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim => ?_⟩
  obtain ⟨κ, hκ, slim, q, hslI, hqt, hst, hconv⟩ :=
    hC n hdim h2n Y X D ε y U ψ hrows t ht L hL D' ξ hξ hD s₀ z hs₀ hup κ₀ Rl Cr hlim
  obtain ⟨c, e, wl, hsl, hwl, hflat, hq⟩ :=
    hA D' ξ hξ hD s₀ z hs₀ (fun k => (le_max_left _ _).trans (hlo k)) hup hy κ₀ Rl Cr hlim κ hκ
      slim q hslI hqt hst hconv
  obtain ⟨V, hVo, hKV, hVb⟩ :=
    hA₁ D' ξ hξ hD s₀ z hs₀ (fun k => (le_max_right _ _).trans (hlo k)) hup hy κ₀ Rl Cr hlim κ
      hκ slim q hslI hqt hst hconv c e wl hsl hwl hflat hq (4 * R + 2) (by linarith)
      (by linarith)
  have hT : Rl.times = Iic 0 := hlim.2.1
  have hI : Rl.times.OrdConnected := by rw [hT]; exact ordConnected_Iic
  have hIn : Rl.times.Nontrivial := by
    rw [hT]; exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  have hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
        (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  have hVs : ∀ x ∈ V, ∀ p : Rl.flow.regularPart,
      (p : Rl.flow.SpaceTime) = c.toSpaceTime (x, ⟨slim, hsl⟩) →
      Ioo (-132 : ℝ) (-1 / 2) ⊆ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes p := by
    intro x hx p hp
    obtain ⟨q₀, G, hq₀, hb⟩ := hVb x hx
    refine hsb n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat p
      (by rw [hp]; exact hslI) q₀ G hq₀ ?_
    rw [hp]
    exact hb
  have h0 : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∈
      Metric.closedBall 0 (4 * R + 2) :=
    Metric.mem_closedBall_self (by linarith)
  have hso : slim ∈ c.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c (e 0, ⟨slim, hsl⟩)
      (weakBckwdsDevSlabLimitChartRegular n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD κ₀ Rl
        Cr hlim c slim hsl hslI (e 0))
  obtain ⟨c', hsl', f, hint, hf, hfc, hfm⟩ :=
    weakBckwdsDev_worldlineChart_of_survivalOn hT hI hIn hcompat
      (fun c₁ s hs hs0 q' => weakBckwdsDevSlabLimitRegularRicciFlat hrows L hξ hD hlim c₁ s hs
        hs0 q') c slim hsl hslI hso V hVo (e 0) (hKV ⟨0, h0, rfl⟩) hVs
  obtain ⟨he, hinj, hmet⟩ := hflat
  have hbsub : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R + 2) ⊆
      Metric.ball 0 (4 * R + 3) := Metric.ball_subset_ball (by linarith)
  have hball : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R + 2),
      e w ∈ V := fun w hw => hKV ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
  have hwl' : wl ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R + 2) := by
    rw [mem_ball_zero_iff]
    linarith
  refine ⟨κ, hκ, c', f ∘ e, wl, slim, hsl', hint, hslI, hwl,
    ⟨hf.comp (he.mono hbsub) hball, ?_, ?_⟩, hst, ?_⟩
  · intro w hw w' hw' hww
    refine hinj (hbsub hw) (hbsub hw') ?_
    have hc : c.toSpaceTime (e w, ⟨slim, hsl⟩) = c.toSpaceTime (e w', ⟨slim, hsl⟩) := by
      rw [← hfc _ (hball w hw), ← hfc _ (hball w' hw')]
      exact congrArg (fun z => c'.toSpaceTime (z, ⟨slim, hsl'⟩)) hww
    exact congrArg Prod.fst (c.injective_toSpaceTime hc)
  · intro s hs w hw u
    have hde : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓡 c.dim)
        e w :=
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hbsub hw))).mdifferentiableAt (by simp)
    have hdf : MDifferentiableAt (𝓡 c.dim) (𝓡 c'.dim) f (e w) :=
      (hf.contMDiffAt (hVo.mem_nhds (hball w hw))).mdifferentiableAt (by simp)
    rw [mfderiv_comp w hdf hde]
    exact (hfm s hs (e w) (hball w hw)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓡 c.dim) e w u)).trans
      (hmet slim ⟨le_rfl, le_rfl⟩ w (hbsub hw) u)
  · rw [Function.comp_apply, hfc _ (hball wl hwl'), hq]
    exact hconv

/-- **hDevWA over hsv_band and (BM′): seven open binders** (hB2, hsv_band, hFS (b-1′), (BM′),
hB3c, hKPlo′, hKPup). J624's `weakBckwdsFlatDevelopmentWA_of_bandSurvival` with (B3) from
`weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival'`. -/
theorem weakBckwdsFlatDevelopmentWA_of_bandSurvival'
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  let hFCQ := weakBckwdsDevStaticConeFarPoleSecondMoment (E := E)
  let e12 := weakBckwdsDevFarCentreEarlyChart_of_coordBound weakBckwdsDevFarCentreCoordBound
    (weakBckwdsDevStaticConeFarPointLimit_of_slabLimit
      (weakBckwdsDevSlabLimit_of_flatRegion hB2
        (weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival' hsb hFS hBM hB3c)))
  let hSC := weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart e12
  let hFarCoord := weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv_lipI
    (weakBckwdsDevFarWorldlineCurv_of_farEarlyChart
      (weakBckwdsDevNoExpansionFarEarlyChart_of_centreChart e12))
    RicciFlow.Analysis.Manifold.riemannianLocalLipOfGradBound
  let hJ := weakBckwdsDevRowLocalJetBoundC3'_of_readEq (limitRowLaplacianReadEqFormula (E := E))
  let hR := limitRowScalarJetOnCompact_of_chartBall (limitRowScalarJetChartBall (E := E))
  let fc := weakBckwdsDevStaticConeFarCoord_of_secondMoment hFCQ
  let sc := weakBckwdsDevStaticConeFarFlat_of_flatRegion hB2
    (weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival' hsb hFS hBM hB3c)
  let fx := weakBckwdsDevStaticConeFarKernel_of_children
    (weakBckwdsDevStaticConeFarKernelPersist_of_children' hKPlo' hKPup fc) fc
  let lip := weakBckwdsDevRowSliceLocalLip'_of_jet
    ⟨weakBckwdsDevRowSliceAtomJetScalar'_of_children hR.1 hR.2, hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩
  weakBckwdsFlatDevelopmentWA_of_sweepSlab_of_capture'
    (weakBckwdsDevWideSlabWorldlineChart_of_children
      (weakBckwdsDevWideSlabWorldlinePoint_of_staticCone fx)
      (weakBckwdsDevWideSlabFarChart_of_staticCone sc))
    (weakBckwdsDevWideSlabCentreDrift_of_children
      (weakBckwdsDevWideSlabCentreCurv_of_staticCone sc fx) weakBckwdsDevWideSlabRowDrift)
    hSC
    (weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall
      (weakBckwdsDevFarKernelMassBall_of_children
        (weakBckwdsDevFarKernelFlatBall_of_staticCone sc fx) weakBckwdsDevFarPStarContainment))
    hFarCoord lip.1 lip.2.1 lip.2.2 limitRowBackwardBallVolumeFloor
    weakBckwdsDevRowRadialKernelDefectTimeShiftSmall'
    weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular'

/-- **(FP) over hB2, hsv_band, hFS (b-1′), (BM′), hB3c.** -/
theorem weakBckwdsDevStaticConeFarPointLimit_of_bandSurvival'
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E :=
  weakBckwdsDevStaticConeFarPointLimit_of_slabLimit
    (weakBckwdsDevSlabLimit_of_flatRegion hB2
      (weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival' hsb hFS hBM hB3c))

/-- **hKPup over hB2, hsv_band, hFS, (BM′), hB3c.** -/
theorem weakBckwdsDevKPup_of_bandSurvival'
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E :=
  weakBckwdsDevStaticConeFarMomentUpper_of_poleDrift
    (weakBckwdsDevStaticConeFarPoleDrift_of_secondMoment weakBckwdsDevOffAxisPoleSecondMoment
      (weakBckwdsDevStaticConeFarPointLimit_of_bandSurvival' hB2 hsb hFS hBM hB3c))

/-- **hKPlo′ over (KS-L) and hB2, hsv_band, hFS, (BM′), hB3c.** -/
theorem weakBckwdsDevKPlo'_of_bandSurvival'
    (hKSL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E)
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E :=
  weakBckwdsDevStaticConeBaseMomentLower'_of_slabSeparation hKSL
    (weakBckwdsDevStaticConeBasePoleDrift_of_secondMoment weakBckwdsDevOffAxisPoleSecondMoment
      (weakBckwdsDevStaticConeFarPointLimit_of_bandSurvival' hB2 hsb hFS hBM hB3c))

/-- **hDevWA over six band leaves with (BM′).** Open binders: hB2, hsv_band, hFS (b-1′), (BM′),
hB3c, (KS-L). -/
theorem weakBckwdsFlatDevelopmentWA_of_bandSixLeaves'
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKSL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_bandSurvival' hB2 hsb hFS hBM hB3c
    (weakBckwdsDevKPlo'_of_bandSurvival' hKSL hB2 hsb hFS hBM hB3c)
    (weakBckwdsDevKPup_of_bandSurvival' hB2 hsb hFS hBM hB3c)

/-! ## The split of (BM′) -/

/-- **The chart read of `q∞` at the slice `s∞`.** `Q : M' → ℝ` reads the limit radial function
at `c(x, s∞)`: some row sequence converges within `C` to `c(x, s∞)` (shifted times `→ s∞`), and
along every such sequence the row radial functions
`qᵢ(pₘ, Tᵢ + sₘ) = 4(-sₘ)(fᵢ - Wᵢ) - Σⱼ yᵢⱼ²` converge to `Q x`. The existence clause makes `Q`
unique (limits in `ℝ`), so (BM-L) is a statement about the true `q∞`. -/
def WeakBckwdsDevChartRadialRead [NeZero (Module.finrank ℝ E)] {Y : ℝ} {k : ℕ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (yr : ∀ j, Fin k → ℝ → (Z j).M → ℝ) (c : R.flow.RegularChart) (slim : ℝ)
    (hslim : slim ∈ c.times) (Q : c.Carrier → ℝ) : Prop :=
  ∀ x : c.Carrier,
    (∃ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (Z (φ (κ m))).M), StrictMono κ ∧
      Tendsto s atTop (𝓝 slim) ∧
      CentredLimitPointsConverge C κ s p (c.toSpaceTime (x, ⟨slim, hslim⟩))) ∧
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (Z (φ (κ m))).M), StrictMono κ →
      Tendsto s atTop (𝓝 slim) →
      CentredLimitPointsConverge C κ s p (c.toSpaceTime (x, ⟨slim, hslim⟩)) →
      Tendsto (fun m => (Z (φ (κ m))).radial (yr (φ (κ m))) ((Z (φ (κ m))).T + s m) (p m))
        atTop (𝓝 (Q x))

variable (E) in
/-- **(BM-Q) The chart read of `q∞` exists, is continuous, and `q∞ > 0` gives a row band**
(Bamler III, `eq_qi_def` at `i = ∞`, l.5748; Bamler II Theorem 9.31). In the setting of (BM),
for a regular chart `c` and `s∞ ∈ [-131, -1] ∩ c.times` there is a continuous
`Q : M' → ℝ` with `WeakBckwdsDevChartRadialRead` such that every `x` with `Q x > 0` has
`c(x, s∞)` in a row radial band `(q₀, G)`, `q₀ > 0`.

*Why true.* `c(M' × {s∞}) ⊆ ℛ`. Bamler II Theorem 9.31 gives diffeomorphisms `ψᵢ` with smooth
convergence on compacts of `ℛ` and `ψᵢ(z) → z` within `Cr`; along any row sequence converging
within `Cr` to a regular point the points are eventually `ψᵢ`-close to it, so `fᵢ → f∞`,
`yᵢ → y∞` (normalised, `Σ yᵢⱼ²` is rotation invariant) and `Wᵢ → W∞` (forced by the
selfsimilar identity on `ℛ`), whence `qᵢ → q∞ = 4τ(f∞ - W∞) - |y∞|²`; `Q x := q∞(c(x, s∞))` is
smooth. If `Q x > 0`, the existing sequence has eventually `qᵢ ≥ Q x / 2` and `fᵢ ≤ f∞ + 1`,
which is the band `(Q x / 2, f∞(c(x, s∞)) + 1)`. Size: 150–250 (split: existence of
approximants; convergence of `qᵢ`; continuity; band). -/
def WeakBckwdsDevSlabChartRadialBandStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
    ∃ Q : c.Carrier → ℝ, Continuous Q ∧
      WeakBckwdsDevChartRadialRead Cr (fun j => y (L.subsequence (ξ j))) c slim hslim Q ∧
      ∀ x : c.Carrier, 0 < Q x → ∃ q₀ G : ℝ, 0 < q₀ ∧
        WeakBckwdsDevRadialBand Cr (fun j => y (L.subsequence (ξ j)))
          (c.toSpaceTime (x, ⟨slim, hslim⟩)) q₀ G

variable (E) in
/-- **(BM-L) `√q∞` is `1`-Lipschitz along a flat slice ball** (Bamler III,
`eq_q_infty_idenitities`, l.5753: `|∇q∞|² = 4q∞` on `ℛ`). In the setting of (BM), for a regular
chart `c`, `s∞ ∈ [-131, -1] ∩ c.times`, a continuous chart read `Q` of `q∞` at `s∞` and a flat
region `e` of `c` on `B(0, ρ)` at `s∞`, `√Q(e v) ≤ √Q(e w) + ‖v - w‖` for `v, w ∈ B(0, ρ)`.

*Why true.* `Q = q∞ ∘ c(·, s∞)` (the read is unique) is smooth on `M'` with
`|∇Q|²_{g'_{s∞}} = 4Q` (l.5753 at `i = ∞`: smooth limit of the almost-radial identities of the
rows, Bamler II Theorem 9.31), so `|∇√(Q + δ)| ≤ 1` for `δ > 0`. The curve
`γ(σ) = e(w + σ(v - w))`, `σ ∈ [0, 1]`, stays in `e(B(0, ρ))` (convexity) and has
`g'_{s∞}`-speed `‖v - w‖` (`e` is Euclidean for `g'_{s∞}`), so
`√(Q + δ)(e v) ≤ √(Q + δ)(e w) + ‖v - w‖`; let `δ → 0`. Only the Riemannian metric `g'_{s∞}`
along `γ ⊆ ℛ` is used, never `d_s`. Size: 100–150. -/
def WeakBckwdsDevSlabChartRadialEikonalStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
  ∀ Q : c.Carrier → ℝ, Continuous Q →
    WeakBckwdsDevChartRadialRead Cr (fun j => y (L.subsequence (ξ j))) c slim hslim Q →
  ∀ (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier) (ρ : ℝ),
    LimitChartFlatStaticRegion c e ρ slim slim →
  ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ,
  ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ,
    Real.sqrt (Q (e v)) ≤ Real.sqrt (Q (e w)) + ‖v - w‖

variable (E) in
/-- **(BM-F) The row radial function is large at far points** (Bamler III, l.7262–7277; Bamler I
Theorem 7.2, Gaussian upper bound, and Proposition 3.13, `Var ≤ H_n τ`). In the setting of (BM),
for every `C` and `M` there is `A₁` such that far points `zₖ` at times `s₀ₖ ∈ [Tₖ - 131, tₖ]`
with `∫ d_{s₀ₖ}(zₖ, ·) dν_{pₖ,Tₖ; s₀ₖ} ≥ A₁` and `|yₖ(zₖ, s₀ₖ)| ≤ C` eventually have row radial
function `qₖ(zₖ, s₀ₖ) ≥ M`.

*Why true.* `τ = Tₖ - s₀ₖ ∈ [1, 131]`. With `zₖ*` an `H_n`-centre,
`∫ d(zₖ, ·) dν ≤ d(zₖ, zₖ*) + √(H_n τ)`, so `d(zₖ, zₖ*) ≥ A₁ - √(131 H_n)`. The Gaussian upper
bound `K ≤ C(Y) τ^{-n/2} exp(-d²(zₖ*, ·)/(10τ))` (entropy `≥ -Y` from the row hypotheses) gives
`4τ(fₖ - Wₖ) ≥ (2/5) d² - C'(n, Y)` (`Wₖ ∈ [-Y, 0]`), and `Σ yₖⱼ² ≤ (n - 2) C²`; so
`qₖ ≥ (2/5)(A₁ - √(131 H_n))² - C'(n, Y) - (n - 2) C² ≥ M` for `A₁` large. Purely at the
rows: no limit, no `q∞`. Size: 150–250. -/
def WeakBckwdsDevSlabFarRowRadialFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C M : ℝ, ∃ A₁ : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₁ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k j, |y (L.subsequence (ξ k)) j (s₀ k) (z k)| ≤ C) →
    ∀ᶠ k in atTop, M ≤ (weakBckwdsDevSlabRows h L hξ hD k).radial (y (L.subsequence (ξ k)))
      ((weakBckwdsDevSlabRows h L hξ hD k).T + (s₀ k - (X (L.subsequence (ξ k))).time)) (z k)

/-- **(BM′) over (BM-Q), (BM-L), (BM-F).** (BM-F) at `M = (ρ + 2)²` and the read along the far
points give `Q(e w∞) ≥ (ρ + 2)²`; (BM-L) from `w∞` (`‖w∞‖ < 1 ≤ ρ`) gives
`√Q(e w) ≥ ρ + 2 - ‖w∞ - w‖ > 0` on `e(B̄(0, ρ'))`; `V = {Q > 0}` is open, with bands by
(BM-Q). -/
theorem weakBckwdsDevSlabFarLimitFlatBand'_of_children
    (hQ : WeakBckwdsDevSlabChartRadialBandStatement.{u} E)
    (hL : WeakBckwdsDevSlabChartRadialEikonalStatement.{u} E)
    (hF : WeakBckwdsDevSlabFarRowRadialFloorStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm C ρ hρ
  obtain ⟨A₁, hA⟩ := hF n hn h2 Y X D ε y U ψ h t ht L hLm C ((ρ + 2) ^ 2)
  refine ⟨A₁, fun D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hslI hqt hst hconv
    c e wlim hslim hwl hflat hq ρ' hρ' hρρ' => ?_⟩
  obtain ⟨Q, hQc, hread, hband⟩ :=
    hQ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI
  have hconv' := hconv
  rw [← hq] at hconv'
  have hT := (hread (e wlim)).2 κ _ (fun k => z (κ₀ (κ k))) hκ hst hconv'
  have hκκ : Tendsto (fun m => κ₀ (κ m)) atTop atTop := (hlim.1.comp hκ).tendsto_atTop
  have hQw : (ρ + 2) ^ 2 ≤ Q (e wlim) :=
    ge_of_tendsto hT (hκκ.eventually (hA ξ hξ hD s₀ z hs₀ hlo hy))
  have hsq : ρ + 2 ≤ Real.sqrt (Q (e wlim)) := Real.le_sqrt_of_sq_le hQw
  refine ⟨Q ⁻¹' Ioi 0, isOpen_Ioi.preimage hQc, ?_, fun x hx => hband x hx⟩
  rintro _ ⟨w, hw, rfl⟩
  have hw' : ‖w‖ ≤ ρ' := mem_closedBall_zero_iff.mp hw
  have hwb : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ :=
    mem_ball_zero_iff.mpr (by linarith)
  have hwlb : wlim ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ :=
    mem_ball_zero_iff.mpr (by linarith)
  have hlip := hL n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI Q
    hQc hread e ρ hflat wlim hwlb w hwb
  have hdist : ‖wlim - w‖ ≤ ‖wlim‖ + ‖w‖ := norm_sub_le _ _
  exact Real.sqrt_pos.mp (by linarith)

/-- **hDevWA over eight leaves**: hB2, hsv_band, hFS (b-1′), (BM-Q), (BM-L), (BM-F), hB3c,
(KS-L). -/
theorem weakBckwdsFlatDevelopmentWA_of_bandEightLeaves
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hQ : WeakBckwdsDevSlabChartRadialBandStatement.{u} E)
    (hL : WeakBckwdsDevSlabChartRadialEikonalStatement.{u} E)
    (hF : WeakBckwdsDevSlabFarRowRadialFloorStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKSL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_bandSixLeaves' hB2 hsb hFS
    (weakBckwdsDevSlabFarLimitFlatBand'_of_children hQ hL hF) hB3c hKSL

end RicciFlow.Bamler.Structure
