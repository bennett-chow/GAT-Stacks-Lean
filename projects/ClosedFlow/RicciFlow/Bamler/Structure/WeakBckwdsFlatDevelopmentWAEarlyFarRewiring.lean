/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitEarlyFarRedesign
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitFlatBandPrime

/-! # hDevWA over (b-1‴): the early-far rewiring of the J646 closer (job J656)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
`Cl_x_p_i_existence` with `t* = T - 133` (lines 7213–7238) and `Cl_x_pp_no_expansion`
(lines 7240–7277).

J641 (`WeakBckwdsDevSlabFarLimitEarlyFarRedesign`) replaced hFS (b-1′) by (b-1‴)
`WeakBckwdsDevSlabFarLimitRegularBallEarlyStatement`, which also asks for the early separation
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ z` at `T - 133`. This file rewires the J646 closer
`weakBckwdsFlatDevelopmentWA_of_bandEightLeaves` onto (b-1‴).

## The map (J646 closer, `WeakBckwdsDevSlabFarLimitFlatBandPrime.lean:482`)

Each node is marked (a) generic in the far-ness hypothesis, so it is reused verbatim, or (b) it
needs a primed copy that threads the early separation.

* (b-1′) hFS. Replaced by (b-1‴). Its only use is in (B3-b).
* (B3-b) `weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall'`
  (`WeakBckwdsDevSlabLimitRegularLevelRedesign.lean:169`). (b): (B3-b‴) below, PROVED (copy).
* (BM′) `WeakBckwdsDevSlabFarLimitFlatBandStatement'` (J646 :80). (a): it keeps own-time
  far-ness, and the copy still has it. Taken as one opaque binder (J655 closes it over BM-Q′,
  BM-L′ and BM-F).
* (B3) `weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival'` (J646 :138). (b): (B3‴) below,
  PROVED (copy). hsv_band, (BM′) and hB3c are applied unchanged.
* (G) `weakBckwdsDevSlabLimitGlue` (`WeakBckwdsDevSlabLimitDesign.lean:264`) with the proved
  compactness `limitRowSubseqSlabLimit` and hB2. (b): (G‴) below, PROVED (copy). hB2 unchanged.
* (SL) `WeakBckwdsDevSlabLimitStatement` (`WeakBckwdsDevStaticConeSlabLimitSplit.lean:92`). (b):
  (SL‴) `WeakBckwdsDevSlabLimitEarlyStatement` below.
* (SC) `weakBckwdsDevStaticConeFarFlat_of_slabLimit`, (FP)
  `weakBckwdsDevStaticConeFarPointLimit_of_slabLimit` (`…StaticConeSlabLimitSplit.lean:362`).
  (b): (SC‴), (FP‴), each with the early separation.
* Consumers of (SC) and (FP): (WC2) `weakBckwdsDevWideSlabFarChart_of_staticCone` (:195),
  (D-K) `weakBckwdsDevWideSlabCentreCurv_of_staticCone` (:237), (K1-a)
  `weakBckwdsDevFarKernelFlatBall_of_staticCone` (:276), all in
  `WeakBckwdsDevStaticConeLimitSplit.lean`; (e12) `weakBckwdsDevFarCentreEarlyChart_of_coordBound`
  (`WeakBckwdsDevCentreKernelDistProof.lean:117`); hKPup
  (`weakBckwdsDevStaticConeFarMomentUpper_of_poleDrift`, `…FarPoleDrift_of_secondMoment`); hKPlo′
  (`weakBckwdsDevStaticConeBaseMomentLower'_of_slabSeparation`, over hKSL). (b): each needs a ‴
  copy in which `x'` is early-far by (1‴), and the early separation of the point where (SC‴) or
  (FP‴) is applied comes from `weakBckwdsDevKernelFar_repointed_of_close` (J641) and
  `weakBckwdsDevEarlyKernelSeparation_ge_of_test` below.
* (FX) `weakBckwdsDevStaticConeFarKernel_of_children`, (KP) `…FarKernelPersist_of_children'`,
  (WP) `weakBckwdsDevWideSlabWorldlinePoint_of_staticCone`, (e12)'s consumers
  `weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart`, `…FarEarlyChart_of_centreChart`,
  and the terminal `weakBckwdsFlatDevelopmentWA_of_sweepSlab_of_capture'`
  (`WeakBckwdsDevNoExpansionCapturePrimeConsumer.lean:343`). (b) where they carry `x'`: the
  frozen terminal statements quantify over `x'` far at `t`, so the ‴ terminal must choose `x'`
  by (1‴). The leaves that do not mention far-ness (lip, hVol, hKDTime, hLapTime, the row
  drift, `weakBckwdsDevWideSlabCentreLocate`, `weakBckwdsDevFarPStarContainment`) are (a).

## What is proved here, and what is left

Proved: (B3-b‴) ⇐ (b-1‴); (B3‴) ⇐ hsv_band + (B3-b‴) + (BM′) + hB3c; (G‴), so (SL‴) ⇐ hB2 +
(B3‴); the early-separation bridge `weakBckwdsDevEarlyKernelSeparation_ge_of_test`; and the top
closer `weakBckwdsFlatDevelopmentWA_of_bandEightLeavesEarlyFar` over hB2, hsv_band, (b-1‴),
(BM′) (one opaque binder; J655 proves it over BM-Q′, BM-L′, BM-F), hB3c, hKSL, (1‴) and one glue
child, (T‴)
`WeakBckwdsDevEarlyFarTerminalRewiringStatement`: hDevWA ⇐ (SL‴) + (1‴) + hKSL. That child is
the rewiring of every consumer of (SC) and (FP) listed above.

Nothing here uses hstar, `NashRow*`, `hessTensorAt`, `Box216BridgeTransport`, hDevWA, a spine
box, `d_s|ℛ = d_g`, a single-circle link or time-shift invariance. No frozen statement changes.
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

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## (B3-b‴) -/

variable (E) in
/-- **(B3-b‴) far-point limits carry flat slice balls, given early far-ness.** This is (B3-b)
`WeakBckwdsDevSlabFarLimitFlatSliceStatement` with the extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ₖ zₖ` (`Cl_x_p_i_existence` (b), line 7216, at
`t* = T - 133`). Proved below from (b-1‴). -/
def WeakBckwdsDevSlabFarLimitFlatSliceEarlyStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C R : ℝ, 0 < R → ∃ A₀ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k, A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence (ξ k))) (s₀ k) (z k)) →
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
    ∃ (c : Rl.flow.RegularChart)
      (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
      (wlim : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hslim : slim ∈ c.times),
      ‖wlim‖ < 1 ∧ LimitChartFlatStaticRegion c e (4 * R + 3) slim slim ∧
      c.toSpaceTime (e wlim, ⟨slim, hslim⟩) = q

/-- **(B3-b‴) over (b-1‴).** `weakBckwdsDevSlabFarLimitFlatSlice_of_regularBall'` verbatim, with
the early separation passed to (b-1‴). -/
theorem weakBckwdsDevSlabFarLimitFlatSliceEarly_of_regularBallEarly
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallEarlyStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitFlatSliceEarlyStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨α₀, hα₀, hS'⟩ := hFS n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hpi := Real.pi_pos
  have hα₁ : 0 < min α₀ (Real.pi / 2) := lt_min hα₀ (by positivity)
  have hsin : 0 < Real.sin (min α₀ (Real.pi / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi hα₁ (by linarith [min_le_right α₀ (Real.pi / 2)])
  have hΛ : 0 < (4 * R + 4) / Real.sin (min α₀ (Real.pi / 2)) := by positivity
  obtain ⟨A₀, hA⟩ := hS' C _ hΛ
  refine ⟨A₀, fun D' ξ hξ hD s₀ z hs₀ hlo hearly hup hy κ₀ Rl Cr hlim κ hκ slim q hslI hqt hst
    hconv => ?_⟩
  obtain ⟨c, dev, hslim, i, j, r, α, hij, hr, hα, hαle, ⟨hsm, hinj, hiso⟩, hq⟩ :=
    hA D' ξ hξ hD s₀ z hs₀ hlo hearly hup hy κ₀ Rl Cr hlim κ hκ slim q hslI hqt hst hconv
  have hsinle : Real.sin (min α₀ (Real.pi / 2)) ≤ Real.sin α :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hαle
      ((min_le_left _ _).trans hα)
  have hkey : 4 * R + 4 ≤ r * Real.sin α := by
    have h1 : (4 * R + 4) / Real.sin (min α₀ (Real.pi / 2)) *
        Real.sin (min α₀ (Real.pi / 2)) = 4 * R + 4 := div_mul_cancel₀ _ hsin.ne'
    calc 4 * R + 4 = (4 * R + 4) / Real.sin (min α₀ (Real.pi / 2)) *
          Real.sin (min α₀ (Real.pi / 2)) := h1.symm
      _ ≤ r * Real.sin α := mul_le_mul hr hsinle hsin.le (hΛ.le.trans hr)
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R + 3) ⊆
      weakBckwdsDevSectorProduct i j r α := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    exact mem_weakBckwdsDevSectorProduct_of_norm_lt hij (by linarith)
  refine ⟨c, dev, 0, hslim, by simp, ⟨hsm.mono hball, hinj.mono hball, ?_⟩, hq⟩
  intro s hs v hv u
  obtain rfl : s = slim := le_antisymm hs.2 hs.1
  exact hiso v (hball hv) u

/-! ## (B3‴) -/

variable (E) in
/-- **(B3‴) far-point limits lie in static flat regions, given early far-ness.** This is (B3)
`WeakBckwdsDevSlabFarLimitFlatRegionStatement` with the extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ₖ zₖ`. Proved below over hsv_band, (B3-b‴), (BM′)
and hB3c. -/
def WeakBckwdsDevSlabFarLimitFlatRegionEarlyStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C R : ℝ, 0 < R → ∃ A₀ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k, A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence (ξ k))) (s₀ k) (z k)) →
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
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (c : Rl.flow.RegularChart)
      (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
      (wlim : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (slim : ℝ) (hslim : slim ∈ c.times),
      Icc (-131 : ℝ) (-1) ⊆ interior c.times ∧ slim ∈ Icc (-131 : ℝ) (-1) ∧ ‖wlim‖ < 1 ∧
      LimitChartFlatStaticRegion c e (4 * R + 2) (-131) (-1) ∧
      Tendsto (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop
        (𝓝 slim) ∧
      CentredLimitPointsConverge Cr κ
        (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
        (fun k => z (κ₀ (κ k))) (c.toSpaceTime (e wlim, ⟨slim, hslim⟩))

/-- **(B3‴) over hsv_band, (B3-b‴), (BM′) and hB3c.** J646's
`weakBckwdsDevSlabFarLimitFlatRegion_of_bandSurvival'` verbatim, with (B3-b‴) in place of
(B3-b); the early separation is passed only to (B3-b‴). -/
theorem weakBckwdsDevSlabFarLimitFlatRegionEarly_of_bandSurvival
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitFlatSliceEarlyStatement.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E)
    (hC : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitFlatRegionEarlyStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₀, hA⟩ := hFS n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₁, hA₁⟩ := hBM n hdim h2n Y X D ε y U ψ hrows t ht L hL C (4 * R + 3) (by linarith)
  refine ⟨max A₀ A₁, fun D' ξ hξ hD s₀ z hs₀ hlo hearly hup hy κ₀ Rl Cr hlim => ?_⟩
  obtain ⟨κ, hκ, slim, q, hslI, hqt, hst, hconv⟩ :=
    hC n hdim h2n Y X D ε y U ψ hrows t ht L hL D' ξ hξ hD s₀ z hs₀ hup κ₀ Rl Cr hlim
  obtain ⟨c, e, wl, hsl, hwl, hflat, hq⟩ :=
    hA D' ξ hξ hD s₀ z hs₀ (fun k => (le_max_left _ _).trans (hlo k))
      (fun k => (le_max_left _ _).trans (hearly k)) hup hy κ₀ Rl Cr hlim κ hκ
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

/-! ## (SL‴) and (G‴) -/

variable (E) in
/-- **(SL‴) the slab-limit input, given early far-ness.** This is (SL)
`WeakBckwdsDevSlabLimitStatement` with the extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ₖ zₖ`. Proved below over hB2 and (B3‴). -/
def WeakBckwdsDevSlabLimitEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C R : ℝ, 0 < R → ∃ A₀ : ℝ, ∀ D' : ℝ,
  ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (φ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (φ k))).time - 131) (t (L.subsequence (φ k)))) →
    (∀ k, A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (φ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (φ k))).data.S.base.metric
            (X (L.subsequence (φ k))).kernel (X (L.subsequence (φ k))).time
            (X (L.subsequence (φ k))).data.basepoint (s₀ k)))) →
    (∀ k, A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence (φ k))) (s₀ k) (z k)) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (φ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (φ k))).data.S.base.metric
            (X (L.subsequence (φ k))).kernel (X (L.subsequence (φ k))).time
            (X (L.subsequence (φ k))).data.basepoint (s₀ k))) ≤ D') →
    (∀ k j, |y (L.subsequence (φ k)) j (s₀ k) (z k)| ≤ C) →
    ∃ φ' : ℕ → ℕ, StrictMono φ' ∧
    ∃ (χ : ∀ k, PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) ∞)
      (w : ℕ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (η : ℕ → ℝ),
      Tendsto w atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
        (χ k).source = Metric.ball 0 (4 * R) ∧
        χ k (w k) = (z (φ' k) : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence (φ (φ' k)))).time - 131) (t (L.subsequence (φ (φ' k)))),
          WideSlabChartControlled (X (L.subsequence (φ (φ' k)))) s (η k) (χ k) ∧
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R),
            Real.sqrt (normSq0S ((X (L.subsequence (φ (φ' k)))).data.S.base.metric s) (χ k v) 4
              ((X (L.subsequence (φ (φ' k)))).data.S.base.rm04 s (χ k v))) ≤ η k

/-- **(G‴) the slab-limit glue with early far-ness.** `weakBckwdsDevSlabLimitGlue` verbatim, with
the proved compactness `limitRowSubseqSlabLimit`, and the early separation passed to (B3‴). -/
theorem weakBckwdsDevSlabLimitEarly_of_flatRegionEarly
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hB3 : WeakBckwdsDevSlabFarLimitFlatRegionEarlyStatement.{u} E) :
    WeakBckwdsDevSlabLimitEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hcpt := limitRowSubseqSlabLimit (E := E)
  obtain ⟨A₀, hA⟩ := hB3 n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  refine ⟨A₀, fun D' φ hφ s₀ z hs₀ hlo hearly hup hy => ?_⟩
  have hσ : Tendsto (fun j => L.subsequence (φ j)) atTop atTop :=
    (L.strictMono.comp hφ).tendsto_atTop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((hrows.window_tendsto.comp hσ).eventually_gt_atTop 1)
  have hξ : StrictMono (fun j => φ (j + M)) := fun a b hab => hφ (by omega)
  have hD : ∀ j, 1 < D (L.subsequence ((fun j => φ (j + M)) j)) := fun j => hM (j + M) (by omega)
  have htol := (hrows.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨κ₀, hκ₀, Rl, Cr, hlim⟩ := hcpt Y (weakBckwdsDevSlabRows hrows L hξ hD) htol id
    strictMono_id
  obtain ⟨κ, hκ, c, e, wl, sl, hsl, hint, hslI, hwl, hreg, hst, hconv⟩ :=
    hA D' (fun j => φ (j + M)) hξ hD (fun k => s₀ (k + M)) (fun k => z (k + M))
      (fun k => hs₀ (k + M)) (fun k => hlo (k + M)) (fun k => hearly (k + M))
      (fun k => hup (k + M)) (fun k j => hy (k + M) j) (id ∘ κ₀) Rl Cr hlim
  have hwl2 : wl ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R + 2) := by
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨χ, w, η, hw, hη, hev⟩ := hB2 n hdim h2n Y X D ε y U ψ hrows t L
    (fun j => φ (j + M)) hξ hD (id ∘ κ₀) Rl Cr hlim c e (4 * R + 2) (-131) (-1) hint
    (by norm_num) hreg wl sl hsl hwl2 hslI κ hκ _ _ hst hconv (4 * R + 1) (by linarith)
  have hmono : StrictMono (fun k => (id ∘ κ₀) (κ k) + M) :=
    fun a b hab => by
      have := (hκ₀.comp hκ) hab
      simp only [Function.comp_apply, id] at this ⊢
      omega
  refine ⟨fun k => (id ∘ κ₀) (κ k) + M, hmono,
    fun k => wideSlabRecentredChart (χ k) wl (Metric.ball 0 (4 * R)) Metric.isOpen_ball,
    fun k => w k - wl, η, ?_, hη, ?_⟩
  · simpa using hw.sub_const wl
  filter_upwards [hev] with k hk
  obtain ⟨hsrc, hzk, hctl⟩ := hk
  have hsub : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R),
      x + wl ∈ (χ k).source := by
    intro x hx
    rw [hsrc, mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hx
    calc ‖x + wl‖ ≤ ‖x‖ + ‖wl‖ := norm_add_le _ _
      _ < 4 * R + 1 := by linarith
  refine ⟨wideSlabRecentredChart_source (χ k) wl _ Metric.isOpen_ball hsub, ?_, ?_⟩
  · rw [wideSlabRecentredChart_apply, sub_add_cancel]
    exact hzk
  intro s hs
  have hts := ht (L.subsequence (φ ((id ∘ κ₀) (κ k) + M)))
  have hs' : s - (X (L.subsequence (φ ((id ∘ κ₀) (κ k) + M)))).time ∈ Icc (-131 : ℝ) (-1) :=
    ⟨by linarith [hs.1], by linarith [hs.2, hts.1]⟩
  obtain ⟨hc, hrm⟩ := hctl _ hs'
  have hT : (X (L.subsequence (φ ((id ∘ κ₀) (κ k) + M)))).time +
      (s - (X (L.subsequence (φ ((id ∘ κ₀) (κ k) + M)))).time) = s := by ring
  rw [hT] at hc hrm
  refine ⟨?_, fun v hv => ?_⟩
  · intro x hx u
    rw [wideSlabRecentredChart_source (χ k) wl _ Metric.isOpen_ball hsub] at hx
    rw [wideSlabRecentredChart_mfderiv (χ k) wl _ Metric.isOpen_ball (hsub x hx)]
    exact hc (x + wl) (hsub x hx) u
  · have hv' : v + wl ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (4 * R + 1) := hsrc ▸ hsub v hv
    rw [wideSlabRecentredChart_apply]
    exact hrm (v + wl) hv'

/-! ## The early-separation bridge -/

/-- A `1`-Lipschitz test separates two probability measures by at most the mean distance
`∫∫ d(a, b) dν(b) dμ(a)`. -/
private theorem integral_sub_le_integral_integral_of_lip {M : Type*} {m : MeasurableSpace M}
    (μ ν : Measure M) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (d : M → M → ℝ)
    (h : M → ℝ) (hh : ∀ a b, h a - h b ≤ d a b) (hhμ : Integrable h μ) (hhν : Integrable h ν)
    (hdν : ∀ a, Integrable (d a) ν) (hFμ : Integrable (fun a => ∫ b, d a b ∂ν) μ) :
    (∫ a, h a ∂μ) - ∫ b, h b ∂ν ≤ ∫ a, (∫ b, d a b ∂ν) ∂μ := by
  have hpt : ∀ a, h a ≤ (∫ v, h v ∂ν) + ∫ b, d a b ∂ν := by
    intro a
    have hle : (∫ _b, h a ∂ν) ≤ ∫ b, (h b + d a b) ∂ν :=
      integral_mono (integrable_const _) (hhν.add (hdν a)) fun b => by linarith [hh a b]
    rwa [integral_const, probReal_univ, one_smul, integral_add hhν (hdν a)] at hle
  have hle : (∫ a, h a ∂μ) ≤ ∫ a, ((∫ v, h v ∂ν) + ∫ b, d a b ∂ν) ∂μ :=
    integral_mono hhμ ((integrable_const _).add hFμ) hpt
  rw [integral_add (integrable_const _) hFμ, integral_const, probReal_univ, one_smul] at hle
  linarith

/-- **A Kantorovich–Rubinstein test bounds the early separation from below.** If a
`1`-Lipschitz test `h` for `d_{T-133}` separates `ν_{z, s₀; T-133}` from `ν_{x, T; T-133}` by
`A`, then `A ≤ weakBckwdsDevEarlyKernelSeparation X s₀ z`. With
`weakBckwdsDevKernelFar_repointed_of_close` (J641), this turns early far-ness of `x'` into the
early separation that (b-1‴), (B3-b‴), (B3‴) and (SL‴) ask for. -/
theorem weakBckwdsDevEarlyKernelSeparation_ge_of_test (X : ClosedUnitRicciSource.{u} E)
    {s₀ A : ℝ} {z : X.data.M}
    (has : X.kernelStart ≤ X.time - 133) (hss : X.time - 133 ≤ s₀) (hsT : s₀ ≤ X.time)
    (h : X.data.M → ℝ) (hh : ∀ a b, |h a - h b| ≤ weakBckwdsDevDist X (X.time - 133) a b)
    (hA : A ≤ (∫ v, h v ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z
          (X.time - 133))) -
        ∫ v, h v ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
          X.data.basepoint (X.time - 133))) :
    A ≤ weakBckwdsDevEarlyKernelSeparation X s₀ z := by
  have : IsProbabilityMeasure (conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z
      (X.time - 133)) := X.isKernel.isProbabilityMeasure_conjugate has hss hsT z
  have : IsProbabilityMeasure (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
      X.data.basepoint (X.time - 133)) :=
    X.isKernel.isProbabilityMeasure_conjugate has (by linarith) le_rfl X.data.basepoint
  have hcont : Continuous h := by
    let : PseudoMetricSpace X.data.M :=
      (X.data.S.base.metric (X.time - 133)).toPseudoMetricSpace
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact hh a b
  have hd : ∀ a, Continuous fun b => weakBckwdsDevDist X (X.time - 133) a b := fun a =>
    continuous_riemannianEDistOf_toReal (X.data.S.base.metric (X.time - 133)) a
  have hdi : ∀ a, Integrable (fun b => weakBckwdsDevDist X (X.time - 133) a b)
      (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint
        (X.time - 133)) := fun a =>
    (hd a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF1 : ∀ a a', (∫ b, weakBckwdsDevDist X (X.time - 133) a b
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint
          (X.time - 133))) ≤
      (∫ b, weakBckwdsDevDist X (X.time - 133) a' b
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint
          (X.time - 133))) + weakBckwdsDevDist X (X.time - 133) a a' := by
    intro a a'
    have hle : (∫ b, weakBckwdsDevDist X (X.time - 133) a b
          ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint
            (X.time - 133))) ≤
        ∫ b, (weakBckwdsDevDist X (X.time - 133) a' b + weakBckwdsDevDist X (X.time - 133) a a')
          ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint
            (X.time - 133)) :=
      integral_mono (hdi a) ((hdi a').add (integrable_const _)) fun b => by
        linarith [weakBckwdsDevDist_triangle X (X.time - 133) a a' b]
    rwa [integral_add (hdi a') (integrable_const _), integral_const, probReal_univ,
      one_smul] at hle
  have hFc : Continuous fun a => ∫ b, weakBckwdsDevDist X (X.time - 133) a b
      ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint
        (X.time - 133)) := by
    let : PseudoMetricSpace X.data.M :=
      (X.data.S.base.metric (X.time - 133)).toPseudoMetricSpace
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a a' => ?_).continuous
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    change _ ≤ weakBckwdsDevDist X (X.time - 133) a a'
    exact abs_sub_le_iff.2 ⟨by linarith [hF1 a a'],
      by linarith [hF1 a' a, weakBckwdsDevDist_comm X (X.time - 133) a a']⟩
  have key := integral_sub_le_integral_integral_of_lip
    (conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z (X.time - 133))
    (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint
      (X.time - 133))
    (fun a b => weakBckwdsDevDist X (X.time - 133) a b) h
    (fun a b => (abs_sub_le_iff.1 (hh a b)).1)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hdi
    (hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  unfold weakBckwdsDevEarlyKernelSeparation
  linarith

/-! ## The remaining glue child and the top closer -/

variable (E) in
/-- **(T‴) the terminal early-far rewiring** (Bamler III, lines 7240–7281). hDevWA follows from
(SL‴), (1‴) and hKSL. This is glue: the J646 terminal composition
(`weakBckwdsFlatDevelopmentWA_of_bandSurvival'`, `WeakBckwdsDevSlabFarLimitFlatBandPrime.lean:219`,
and `weakBckwdsDevKPup_of_bandSurvival'`, `weakBckwdsDevKPlo'_of_bandSurvival'`) with (SL)
replaced by (SL‴). Every consumer of (SC) and (FP) needs a ‴ copy in which `x'` is chosen by
(1‴), so that it is far at `T - 133`. At the point `z` where (SC‴) or (FP‴) is applied, the
early separation then comes from `weakBckwdsDevKernelFar_repointed_of_close` (J641; the needed
`∫ d_{s₀}(z, ·) dν_{x', T; s₀} ≤ C` is the `H_n`-centre bound, or the hypothesis of (FX)) and
`weakBckwdsDevEarlyKernelSeparation_ge_of_test` (below). Split, in dependency order:
(SC‴) ⇐ (SL‴) and (FP‴) ⇐ (SL‴) (copies of `…_of_slabLimit`, 60–120 each); (FX‴), (KP-up‴),
(e12‴) over (FP‴) (100–200); (WC2‴), (D-K‴), (K1-a‴) over (SC‴) and (FX‴) (150–250); the
terminal closer ‴ of `weakBckwdsFlatDevelopmentWA_of_sweepSlab_of_capture'`, with `x'` from
(1‴) (150–300). hKSL is kept as an opaque binder (J654 owns its redesign).

*Why true.* It is the source's argument: `Cl_x_p_i_existence` at `t* = T - 133` chooses `x'`
first, and far-ness only moves forward (`weakBckwdsDevKernelFar_of_earlier`). The conclusion is
hDevWA, a true statement of the paper. -/
def WeakBckwdsDevEarlyFarTerminalRewiringStatement : Prop :=
  WeakBckwdsDevSlabLimitEarlyStatement.{u} E →
    WeakBckwdsDevEarlyFarPointStatement.{u} E →
    WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E →
    WeakBckwdsFlatDevelopmentWAStatement.{u} E

/-- **hDevWA over the early-far leaves.** The J646 closer with hFS (b-1′) replaced by (b-1‴):
open binders hB2, hsv_band, (b-1‴), (BM′), hB3c, hKSL, (1‴), and the glue child (T‴). (BM′) is
one opaque binder: J655 proves it from (BM-Q′), (BM-L′) and BM-F
(`weakBckwdsDevSlabFarLimitFlatBand'_of_children'`), and the final assembly plugs that in. -/
theorem weakBckwdsFlatDevelopmentWA_of_bandEightLeavesEarlyFar
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallEarlyStatement.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKSL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E)
    (hE : WeakBckwdsDevEarlyFarPointStatement.{u} E)
    (hT : WeakBckwdsDevEarlyFarTerminalRewiringStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  hT (weakBckwdsDevSlabLimitEarly_of_flatRegionEarly hB2
      (weakBckwdsDevSlabFarLimitFlatRegionEarly_of_bandSurvival hsb
        (weakBckwdsDevSlabFarLimitFlatSliceEarly_of_regularBallEarly hFS)
        hBM hB3c))
    hE hKSL

end RicciFlow.Bamler.Structure
