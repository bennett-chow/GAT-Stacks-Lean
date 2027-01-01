/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorDensityFloor
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowSurvivalDensityUnscathedPass

/-! # Child (U) of the pole density floor: upper bounds pass to `v^∞`, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.21(a),
density line, and (c)); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Lem_weak_bckwds_pseudo`, lines 7293–7296.

* `limitRowWindowDensityPassUpper`: the mirror image of the proved `limitRowWindowDensityPass`
  (`LimitRowRegularScaleWindowSurvivalDensityUnscathedPass.lean`), with `le_of_tendsto` in place
  of `ge_of_tendsto`: on a window of a far tail, if row points converge within the window
  correspondence to `w ∈ ℛ*` and their pole kernels are eventually `≤ c`, then `v^∞(w) ≤ c`.
* `weakBckwdsDevAnchorUpperPass : WeakBckwdsDevAnchorUpperPassStatement E`: the convergence
  within `C` along `κ` is moved to `φ ∘ κ` (`centredLimitPointsConverge_toSubseq`,
  `isLimitRowSlabLimit_subseq`) and then to the window `(s₀ - 1, 0)` of a far tail, as in the
  proof of `repointedMovingKernelTendsto`; `x∞ ∈ ℛ` is moved into `ℛ*` of the window only by
  `limitRowRegularStar`.
* `weakBckwdsDevAnchorDensityFloor_of_open`: the parent over the three open children (R), (W),
  (P).

No `Thm214Nash`, `hBoot`, `Box210`, `NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input; neither
`ℛ = ℛ*` nor `ℛ* ⊆ ℛ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Upper bounds of the row pole kernels pass to `v^∞`, on a window** (the mirror of
`limitRowWindowDensityPass`). -/
theorem limitRowWindowDensityPassUpper [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a₀ : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a₀)
    (hS : Setting (limitRowWindow Z φ R M a₀) (limitRowWindowCorrespondence Z φ R C M a₀)
      (∅ ∩ Ioo a₀ 0) (bamlerHn (Module.finrank ℝ E)))
    (hIn : ∀ o, (limitRowWindow Z φ R M a₀ o).times.Nontrivial)
    {ns : ℕ → ℕ} (hns : StrictMono ns)
    (w : (limitRowWindow Z φ R M a₀ none).flow.SpaceTime)
    (yw : ∀ k, (limitRowWindow Z φ R M a₀ (some (ns k))).flow.SpaceTime)
    (hc : ((limitRowWindowCorrespondence Z φ R C M a₀).reindex (Option.map ns)).PointConvergesWithin
      (fun o => (extend (P := fun o => limitRowWindow Z φ R M a₀ (Option.map ns o)) w yw
        o).time)
      (fun o => (extend (P := fun o => limitRowWindow Z φ R M a₀ (Option.map ns o)) w yw
        o).point) (∅ ∩ Ioo a₀ 0))
    (hwS : w ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M a₀) (∅ ∩ Ioo a₀ 0)
      hS.ordConnected_times hIn hS.regularPartsCompatible')
    (c : ℝ) (hup : ∀ᶠ k in atTop, (Z (φ (ns k + M))).K (Z (φ (ns k + M))).p
      (Z (φ (ns k + M))).T (show (Z (φ (ns k + M))).M from (yw k).point.val)
      ((Z (φ (ns k + M))).T + ((yw k).time : ℝ)) ≤ c) :
    limitRowStarDensity R hZ.2.1 (R.flow.restrictSpaceTimeEquiv inter_subset_right w).val ≤ c := by
  classical
  have hR : R.times = Iic 0 := hZ.2.1
  have hw0 : (w.time : ℝ) < 0 := w.time.2.1.2.2
  have hwtop : ∃ s' ∈ (Iic (0 : ℝ) ∩ Ioo a₀ 0), (w.time : ℝ) < s' :=
    ⟨(w.time : ℝ) / 2, ⟨mem_Iic.2 (by linarith), by linarith [w.time.2.1.2.1], by linarith⟩,
      by linarith⟩
  -- `w = K.lim(p, t)` for an atlas member along `ns ∘ ns'`
  obtain ⟨ns', hns', hatlas⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' hns
  obtain ⟨K, p, t, hpt, hint⟩ := hatlas w hwS hwtop
  have hc' := pointConvergesWithin_reindex_comp (P := limitRowWindow Z φ R M a₀) hns' hc
  rw [← hpt] at hc'
  have hc'' := (pointConvergesWithin_reindex_map_map_iff (σ := ns ∘ ns') (κ := id)
    (P := limitRowWindow Z φ R M a₀) (C := limitRowWindowCorrespondence Z φ R C M a₀)
    (K.lim.toSpaceTime (p, t)) (fun k => yw (ns' k))).2 hc'
  obtain ⟨q, hq, hqt⟩ := (K.converges_iff id strictMono_id p t _).1 hc''
  have ht0 : (t : ℝ) < 0 := by
    have h := congrArg (fun x => (x.time : ℝ)) hpt
    simp only [RegularChart.toSpaceTime_time] at h
    rw [h]
    exact hw0
  -- the chart densities of the reindexed window family
  let τ : ℕ → ℕ := ns ∘ ns'
  have hτ : StrictMono τ := hns.comp hns'
  let v : ∀ o : Option ℕ, (limitRowWindow Z φ R M a₀ (o.map τ)).flow.SpaceTime → ℝ :=
    fun o => Option.rec (motive := fun o : Option ℕ =>
        (limitRowWindow Z φ R M a₀ (o.map τ)).flow.SpaceTime → ℝ)
      (fun x => limitRowStarDensity R hR (R.flow.restrictSpaceTimeEquiv inter_subset_right x).val)
      (fun k x => (Z (φ (τ k + M))).K (Z (φ (τ k + M))).p (Z (φ (τ k + M))).T x.point.val
        ((Z (φ (τ k + M))).T + (x.time : ℝ))) o
  have hv : ∀ o, ∀ t₀ ∈ interior K.lim.times,
      IsChartDensityBefore (limitRowWindow Z φ R M a₀ (o.map τ)).flow t₀
        ((limitRowWindow Z φ R M a₀ (o.map τ)).conjugate.restrict
          (limitRowWindow Z φ R M a₀ (o.map τ)).flow inter_subset_left) (v o) := by
    rintro (_ | k) t₀ -
    · exact limitRowWindowLimitDensity E Y Z φ R hR M a₀ t₀
    · exact limitRowWindowStageDensity_of_lt Z φ R M a₀ hlt (τ k) t₀
  have hconv := ConvergenceChart.density_tendsto_before (hS.comp_strictMono hτ) K v hv
  -- continuity of the limit density at `(t, p)`
  have hv0 : ∀ x, 0 ≤ v none x := by
    intro x
    have hJr : ∀ s ∈ R.times ∩ Iio 0, ∃ t ∈ R.times ∩ Iio 0, s < t := by
      intro s hs
      have h0 : s < 0 := hs.2
      exact ⟨s / 2, ⟨by rw [hR]; exact show s / 2 ≤ 0 by linarith, show s / 2 < 0 by linarith⟩,
        by linarith⟩
    exact regularPartConjugateDensity_nonneg _ _ _ hJr _
  have hcont : ContinuousAt (pullFun K.lim id (v none)) ((t : ℝ), p) :=
    RegularChart.continuousAt_pullFun_of_isChartDensityBefore (hS.ordConnected_times none) _
      (v none) hv0 (limitRowWindowLimitDensity E Y Z φ R hR M a₀ ((t : ℝ) / 2)) K.lim
      (z := ((t : ℝ), p)) hint (by linarith)
  -- the chart coordinates of `yw (ns' k)` tend to `(t, p)`
  have hSo : IsOpen {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times} :=
    isOpen_interior.preimage continuous_fst
  have hx : ((t : ℝ), p) ∈ {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times} := hint
  have hg : Tendsto (fun k => ((q k).2, (q k).1)) atTop
      (𝓝[{z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times}] ((t : ℝ), p)) := by
    rw [nhdsWithin_eq_nhds.2 (hSo.mem_nhds hx)]
    exact ((continuous_snd.prodMk continuous_fst).tendsto _).comp hqt
  have hlim := hconv.1.tendsto_comp hcont.continuousWithinAt hx hg
  -- the values
  have hval : pullFun K.lim id (v none) ((t : ℝ), p) =
      limitRowStarDensity R hZ.2.1 (R.flow.restrictSpaceTimeEquiv inter_subset_right w).val := by
    simp only [SmoothConvergence.pullFun, dite_eq_left t.2]
    exact congrArg (v none) hpt
  have hev : ∀ᶠ k in atTop,
      pullFun (K.chart k) (K.toCarrier k) (v (some k)) ((q k).2, (q k).1) ≤ c := by
    filter_upwards [hq, hns'.tendsto_atTop.eventually hup] with k hk hlk
    obtain ⟨hkt, -, hkeq⟩ := hk
    have key : pullFun (K.chart k) (K.toCarrier k) (v (some k)) ((q k).2, (q k).1) =
        v (some k) (yw (ns' k)) := by
      have hkt' : (q k).2 ∈ (K.chart k).times := hkt
      simp only [SmoothConvergence.pullFun, dite_eq_left hkt']
      exact congrArg (v (some k)) hkeq
    rw [key]
    exact hlk
  rw [← hval]
  exact le_of_tendsto hlim hev

/-- **Child (U), proved**: `WeakBckwdsDevAnchorUpperPassStatement`. See the module docstring. -/
theorem weakBckwdsDevAnchorUpperPass : WeakBckwdsDevAnchorUpperPassStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ s₀ x xinf hx htime hs₀ hconv c hup
  have hR : R.times = Iic 0 := hZ.2.1
  -- move to `φ ∘ κ`
  obtain ⟨xs, hxs, hb⟩ := centredLimitPointsConverge_toSubseq (Z := Z) (φ := φ) (R := R)
    (C := C) (ψ := κ) (s := fun _ => s₀) (q := x) (p := xinf) hconv
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  -- the window `(s₀ - 1, 0)` of a far tail
  set w : ℝ := s₀ - 1 with hwdef
  have hw0 : w < 0 := by linarith
  obtain ⟨M, hM⟩ := hZ'.exists_setting_restrict hlim w
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial hw0 hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hκM : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  set XB := limitRowFamilyPoint (Z := Z) (φ := (φ ∘ κ)) (R := R) xinf xs with hXB
  have htB : ∀ o : Option ℕ, ((XB (o.map (fun k => k + M))).time : ℝ) ∈ Ioo w 0 := by
    intro o
    cases o with
    | none =>
      change (xinf.time : ℝ) ∈ Ioo w 0
      rw [htime]
      exact ⟨by linarith, hs₀⟩
    | some k =>
      change ((xs (k + M)).time : ℝ) ∈ Ioo w 0
      rw [(hxs (k + M)).1]
      exact ⟨by linarith, hs₀⟩
  have hwB := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTail Z (φ ∘ κ) R M)
    ((thm1528SubseqCorrespondence Z φ R C κ).reindex (Option.map (fun k => k + M))) (Ioo w 0)
    (fun o : Option ℕ => (XB (o.map (fun k => k + M))).time) htB
    (fun o : Option ℕ => (XB (o.map (fun k => k + M))).point) ∅ (hb.comp_strictMono hκM)
  let WB : ∀ o, (limitRowWindow Z (φ ∘ κ) R M w o).flow.SpaceTime := fun o =>
    ⟨⟨(XB (o.map (fun k => k + M))).time,
      ⟨⟨(limitRowTail Z (φ ∘ κ) R M o).subset (XB (o.map (fun k => k + M))).time.2, htB o⟩,
        (XB (o.map (fun k => k + M))).time.2⟩⟩, (XB (o.map (fun k => k + M))).point⟩
  have hWB : (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ)
      M w).PointConvergesWithin
      (fun o => (extend (WB none) (fun n => WB (some n)) o).time)
      (fun o => (extend (WB none) (fun n => WB (some n)) o).point) (∅ ∩ Ioo w 0) := by
    have he : WB = extend (WB none) (fun n => WB (some n)) := by
      funext o
      cases o <;> rfl
    exact (pointConvergesWithin_congr he _).mp hwB
  have hWBid := (pointConvergesWithin_congr
    (extend_comp (P := limitRowWindow Z (φ ∘ κ) R M w) id (WB none) (fun n => WB (some n)))
    _).mp (hWB.comp_strictMono strictMono_id)
  -- `x∞ ∈ ℛ ⊆ ℛ*` of the window (the only use of `ℛ ⊆ ℛ*`)
  have hy : WB none ∈ smoothSet (limitRowWindowCorrespondence Z (φ ∘ κ) R
      (thm1528SubseqCorrespondence Z φ R C κ) M w) (∅ ∩ Ioo w 0) hI hIn hcompat :=
    limitRowRegularStar E Y Z hlim (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) hZ' w M hS
      hI hIn hcompat (limitRowWindowPoint_mem_regularPart Z (φ ∘ κ) R hR M w xinf.time.2
        (htB none) xinf.point hx)
  have hup' : ∀ᶠ k in atTop, (Z ((φ ∘ κ) (id k + M))).K (Z ((φ ∘ κ) (id k + M))).p
      (Z ((φ ∘ κ) (id k + M))).T (show (Z ((φ ∘ κ) (id k + M))).M from (WB (some k)).point.val)
      ((Z ((φ ∘ κ) (id k + M))).T + ((WB (some k)).time : ℝ)) ≤ c := by
    filter_upwards [(tendsto_add_atTop_nat M).eventually hup] with k hk
    have e1 := (hxs (k + M)).1
    have e2 := (hxs (k + M)).2
    change (Z ((φ ∘ κ) (k + M))).K (Z ((φ ∘ κ) (k + M))).p (Z ((φ ∘ κ) (k + M))).T
      (xs (k + M)).point.val
      ((Z ((φ ∘ κ) (k + M))).T + ((xs (k + M)).time : ℝ)) ≤ c
    rw [e1, e2]
    exact hk
  exact limitRowWindowDensityPassUpper hZ' hlt hS hIn strictMono_id (WB none)
    (fun k => WB (some k)) hWBid hy c hup'

/-- **`WeakBckwdsDevAnchorDensityFloorStatement` (3a-D) over the three open children** (R), (W)
and (P); (U) is `weakBckwdsDevAnchorUpperPass`. -/
theorem weakBckwdsDevAnchorDensityFloor_of_open
    (hR : WeakBckwdsDevAnchorRadiusFloorStatement.{u} E)
    (hW : WeakBckwdsDevAnchorKernelW1Statement.{u} E)
    (hP : WeakBckwdsDevAnchorPointLimitStatement.{u} E) :
    WeakBckwdsDevAnchorDensityFloorStatement.{u} E :=
  weakBckwdsDevAnchorDensityFloor_of_children hR hW hP weakBckwdsDevAnchorUpperPass

end RicciFlow.Bamler.Structure
