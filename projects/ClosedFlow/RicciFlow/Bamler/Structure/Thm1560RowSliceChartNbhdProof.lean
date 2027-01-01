/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowSliceChartTransferSplit
import RicciFlow.Bamler.Structure.Thm1560NashBallKidsProof
import RicciFlow.Bamler.Structure.Thm1560RowGeometryClosed
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof

/-! # The chart child of the row-slice chart transfer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_tdrrm` (a), l.4743, and (g),
l.4750–4755, with the flow-box chart of Bamler II, Theorem 9.12 (journal numbering).

* `thm1560_ofReal_le_slabRadius_of_eventually` (**proved**, `Lem_tdrrm` (a)): if the slab radii
  along a row family `aₖ → z` are eventually `> θ`, then `r̃(z) ≥ θ`. As in
  `thm1560WindowRadiusFrequent`, the family read on a far tail of `φ ∘ ψ` is a window family, so
  its radii tend to `r̃(z)`.
* `RegularChart.flowBox_toSpaceTime_eq` (**proved**): the flow-box chart sends `(y, s)` to the
  position `y(s)` of `y` at time `s`; it depends on `y` only, not on the carrier.
* `exists_flowBox_sliceChartNbhd` (**proved**, generic): if `P(x; ρ₂, 0, 0)` and `P(x; A, 0, 0)`
  are unscathed, `r < ρ₂ < A`, and the time of `x` is interior to `I`, the flow box `c₁` over
  `B(x, ρ₂)` is a chart with the conclusions of `Thm1560RowSliceChartNbhdStatement`. Its time
  interval is a neighbourhood of `t(x)` (`IsUnscathed.exists_flowBoxTimes`); `Q` is the image of
  the compact `closure B_{g'_t}(x, ρ₂) × [t - ε, t + ε]` under the larger flow box `c₂` over
  `B(x, A)`, which contains `c₁(y, s) = y(s) = c₂(y, s)`; `K` is the closure of a chart ball of
  `c₁` of radius `< ρ₂`.
* `thm1560RowSliceChartNbhd` (**proved**): `Thm1560RowSliceChartNbhdStatement`. By the first
  lemma `r̃(q) ≥ θ`, so by `Lem_tdrrm` (g) (`thm1560SlabRadiusUnscathed`) the neighbourhoods
  `P(q; A, 0, 0)` are unscathed for `A < θ`; only survival at the time `t` itself is used, the
  survival near `t` comes from the flow-box times.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open TopologicalSpace
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open RicciFlow.Bamler.Volume RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal Topology NNReal Manifold ContDiff
universe u uE

namespace RicciFlow.Bamler.Structure

section Generic

variable {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)

/-- **The flow-box chart is the position map**: `c(y, s) = y(s)`. -/
theorem RegularChart.flowBox_toSpaceTime_eq {t : ℝ} {n : ℕ} (S : Opens (SliceManifold F t n))
    {J : Set ℝ} (hJc : J.OrdConnected) (hJI : J ⊆ I) (hJ : ∀ r ∈ J, J ∈ 𝓝[I] r)
    (hsurv : ∀ y ∈ S, J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : F.regularPart)) (y : S) (s : J) :
    (RegularChart.flowBox hI hIn hcompat S hJc hJI hJ hsurv).toSpaceTime (y, s) =
      (((F.regularPartSpacetime hI hIn hcompat).survivalPoint
        ((y : SliceManifold F t n) : F.regularPart) s : F.regularPart) : F.SpaceTime) :=
  SliceManifold.mk_flowBoxSlice hI hIn hcompat S s (hJI s.2) _ y

/-- **A flow-box chart over a slice ball, with a compact image near `t(x)` and a compact closed
chart ball** (generic). If `P(x; ρ₂, 0, 0)` and `P(x; A, 0, 0)` are unscathed, `0 < r < ρ₂ < A`
and `I` is a neighbourhood of `t(x)`, the flow box over `B(x, ρ₂)` is a regular chart `c` with
`t(x)` among its times and `[t(x) - ε, t(x) + ε] ⊆ c.times`, whose image over that interval lies
in a compact subset of the regular part, whose time-`t(x)` slice lies in `B(x, ρ₂)`, with a point
`y₀` over `x` whose closed chart ball of radius `r` lies in a compact set. -/
theorem exists_flowBox_sliceChartNbhd (x : F.regularPart) {r ρ₂ A : ℝ} (hr : 0 < r)
    (hrρ : r < ρ₂) (hρA : ρ₂ < A)
    (h₁ : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x ρ₂ 0 0)
    (h₂ : (F.regularPartSpacetime hI hIn hcompat).IsUnscathed x A 0 0)
    (hIx : I ∈ 𝓝 ((x : F.SpaceTime).time : ℝ)) :
    ∃ (c : F.RegularChart) (ht : ((x : F.SpaceTime).time : ℝ) ∈ c.times) (ε : ℝ), 0 < ε ∧
      Icc (((x : F.SpaceTime).time : ℝ) - ε) ((x : F.SpaceTime).time + ε) ⊆ c.times ∧
      (∃ Q : Set F.SpaceTime, IsCompact Q ∧ Q ⊆ F.regularPart ∧
        ∀ (y : c.Carrier) (s : c.times),
          (s : ℝ) ∈ Icc (((x : F.SpaceTime).time : ℝ) - ε) ((x : F.SpaceTime).time + ε) →
            c.toSpaceTime (y, s) ∈ Q) ∧
      ((↑) : F.regularPart → F.SpaceTime) ⁻¹'
          range (fun y => c.toSpaceTime (y, ⟨_, ht⟩)) ⊆
        (F.regularPartSpacetime hI hIn hcompat).sliceBall x ρ₂ ∧
      ∃ y₀ : c.Carrier, c.toSpaceTime (y₀, ⟨_, ht⟩) = x.val ∧
        ∃ K : Set c.Carrier, IsCompact K ∧
          {y | riemannianEDistOf (c.metric ((x : F.SpaceTime).time : ℝ)) y₀ y ≤
            ENNReal.ofReal r} ⊆ K := by
  obtain ⟨n, x₀, hx₀⟩ := SliceManifold.exists_val_eq x
  obtain ⟨J, hJc, hJI, hJ, htJ, hJt, -, hsurv⟩ := h₂.exists_flowBoxTimes le_rfl le_rfl
  have hρ₂ : 0 < ρ₂ := hr.trans hrρ
  have hA : 0 < A := hρ₂.trans hρA
  have hball : (F.regularPartSpacetime hI hIn hcompat).sliceBall x ρ₂ ⊆
      (F.regularPartSpacetime hI hIn hcompat).sliceBall x A := fun z hz =>
    ⟨hz.1, hz.2.trans_le (ENNReal.ofReal_le_ofReal hρA.le)⟩
  have hsurv₁ : ∀ y ∈ SliceManifold.sliceBallOpens hI hIn hcompat n x ρ₂,
      J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart) :=
    fun y hy => hsurv _ (hball hy)
  have hsurv₂ : ∀ y ∈ SliceManifold.sliceBallOpens hI hIn hcompat n x A,
      J ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (y : F.regularPart) :=
    fun y hy => hsurv _ hy
  have hJn : J ∈ 𝓝 ((x : F.SpaceTime).time : ℝ) := by
    rw [← nhdsWithin_eq_nhds.2 hIx]
    exact hJt
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.1 hJn
  have hIcc : Icc (((x : F.SpaceTime).time : ℝ) - δ / 2) ((x : F.SpaceTime).time + δ / 2) ⊆ J :=
    fun s hs => hδJ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2])
  have hpre := SliceManifold.preimage_sliceBall_eq_riemannianBallOf hI hIn hcompat x₀ hx₀ ρ₂
  let p₁ : SliceManifold.sliceBallOpens hI hIn hcompat n x ρ₂ :=
    ⟨x₀, SliceManifold.mem_sliceBallOpens_self hI hIn hcompat hx₀ hρ₂⟩
  let p₂ : SliceManifold.sliceBallOpens hI hIn hcompat n x A :=
    ⟨x₀, SliceManifold.mem_sliceBallOpens_self hI hIn hcompat hx₀ hA⟩
  refine ⟨RegularChart.flowBox hI hIn hcompat _ hJc hJI hJ hsurv₁, htJ, δ / 2, half_pos hδ,
    hIcc, ?_, ?_, p₁, ?_, ?_⟩
  · -- the compact image: the larger flow box over the closed `g'_t`-ball of radius `ρ₂`
    let c₂ := RegularChart.flowBox hI hIn hcompat _ hJc hJI hJ hsurv₂
    let T : Set J := {s | (s : ℝ) ∈ Icc (((x : F.SpaceTime).time : ℝ) - δ / 2)
      ((x : F.SpaceTime).time + δ / 2)}
    have hT : IsCompact T := Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc
      fun s hs => ⟨⟨s, hIcc hs⟩, rfl⟩
    have hB : IsCompact (closure (riemannianBallOf (c₂.metric ((x : F.SpaceTime).time : ℝ))
        (p₂ : c₂.Carrier) ρ₂)) :=
      SliceManifold.isCompact_closure_riemannianBallOf_flowBoxMetric_sliceBallOpens hI hIn
        hcompat hx₀ h₂ p₂ rfl hρA
    refine ⟨c₂.toSpaceTime '' (closure (riemannianBallOf (c₂.metric ((x : F.SpaceTime).time : ℝ))
        (p₂ : c₂.Carrier) ρ₂) ×ˢ T), (hB.prod hT).image c₂.isOpenEmbedding_toSpaceTime.continuous,
      ?_, ?_⟩
    · rintro _ ⟨⟨w, s⟩, -, rfl⟩
      rw [show c₂.toSpaceTime (w, s) = _ from
        RegularChart.flowBox_toSpaceTime_eq hI hIn hcompat _ hJc hJI hJ hsurv₂ w s]
      exact Subtype.prop _
    · intro y s hs
      let y' : SliceManifold.sliceBallOpens hI hIn hcompat n x ρ₂ := y
      have hy₂ : (y' : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) ∈
          SliceManifold.sliceBallOpens hI hIn hcompat n x A := hball y'.2
      refine ⟨(⟨y', hy₂⟩, s), ⟨subset_closure ?_, hs⟩, ?_⟩
      · change riemannianEDistOf (SliceManifold.flowBoxMetric hI hIn hcompat
          (SliceManifold.sliceBallOpens hI hIn hcompat n x A) ((x : F.SpaceTime).time : ℝ))
            p₂ ⟨y', hy₂⟩ < ENNReal.ofReal ρ₂
        rw [SliceManifold.flowBoxMetric_self]
        refine
          Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset _ _ _ _
            (fun z hz => hball ((Set.ext_iff.1 hpre z).2 hz)) ?_
        exact (Set.ext_iff.1 hpre _).1 y'.2
      · exact (RegularChart.flowBox_toSpaceTime_eq hI hIn hcompat _ hJc hJI hJ hsurv₂ _ s).trans
          (RegularChart.flowBox_toSpaceTime_eq hI hIn hcompat _ hJc hJI hJ hsurv₁ y s).symm
  · rintro z ⟨y, hy⟩
    let y' : SliceManifold.sliceBallOpens hI hIn hcompat n x ρ₂ := y
    have hy' := (RegularChart.toSpaceTime_flowBox_self hI hIn hcompat _ hJc hJI hJ hsurv₁ htJ
      y).symm.trans hy
    have hz : ((y' : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) : F.regularPart) = z :=
      Subtype.ext hy'
    rw [← hz]
    exact y'.2
  · exact (RegularChart.toSpaceTime_flowBox_self hI hIn hcompat _ hJc hJI hJ hsurv₁ htJ
      _).trans (congrArg Subtype.val hx₀)
  · refine ⟨closure (riemannianBallOf ((RegularChart.flowBox hI hIn hcompat _ hJc hJI hJ
        hsurv₁).metric ((x : F.SpaceTime).time : ℝ)) p₁ ((r + ρ₂) / 2)),
      SliceManifold.isCompact_closure_riemannianBallOf_flowBoxMetric_sliceBallOpens hI hIn
        hcompat hx₀ h₁ p₁ rfl (by linarith), fun y hy => subset_closure ?_⟩
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Lem_tdrrm` (a): an eventual lower bound on the slab radii along `aₖ → z` bounds `r̃(z)`
below.** Read on a far tail of `φ ∘ ψ` and the window `(𝔱z - 1, 0)`, the family `aₖ` is a window
family converging to `z` (as in `thm1560WindowRadiusFrequent`), so its slab radii tend to
`r̃(z)`; they are eventually `> θ`, hence `r̃(z) ≥ θ`. -/
theorem thm1560_ofReal_le_slabRadius_of_eventually [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {ψ : ℕ → ℕ}
    {Rad : R.flow.SpaceTime → ℝ≥0∞} (hRad : Thm1560IsSlabWindowRadius Z φ R C ψ Rad)
    {z : R.flow.SpaceTime} (hz0 : (z.time : ℝ) < 0) {θ : ℝ}
    {a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime} (ha : LimitRowPointConverges C z a)
    (hθa : ∀ᶠ k in atTop,
      ENNReal.ofReal θ < selbrSlabRadius Z R (φ k) (a k).point.val (a k).time) :
    ENNReal.ofReal θ ≤ Rad z := by
  have hψ : StrictMono ψ := hRad.1
  set w : ℝ := (z.time : ℝ) - 1 with hwdef
  have hev : ∀ᶠ k in atTop, ((a k).time : ℝ) ∈ Ioo w 0 :=
    ha.tendsto_time.eventually (Ioo_mem_nhds (by linarith) hz0)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  have hκ : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  set XA := limitRowFamilyPoint z a with hXA
  have htA : ∀ o : Option ℕ, ((XA (o.map (fun k => k + M))).time : ℝ) ∈ Ioo w 0 := by
    intro o
    cases o with
    | none =>
      change (z.time : ℝ) ∈ Ioo w 0
      exact ⟨by linarith, hz0⟩
    | some k =>
      change ((a (k + M)).time : ℝ) ∈ Ioo w 0
      exact hM (k + M) (by omega)
  have hwA := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTail Z φ R M)
    (C.reindex (Option.map (fun k => k + M))) (Ioo w 0)
    (fun o : Option ℕ => (XA (o.map (fun k => k + M))).time) htA
    (fun o : Option ℕ => (XA (o.map (fun k => k + M))).point) ∅ (ha.comp_strictMono hκ)
  let WA : ∀ o, (limitRowWindow Z φ R M w o).flow.SpaceTime := fun o =>
    ⟨⟨(XA (o.map (fun k => k + M))).time,
      ⟨⟨(limitRowTail Z φ R M o).subset (XA (o.map (fun k => k + M))).time.2, htA o⟩,
        (XA (o.map (fun k => k + M))).time.2⟩⟩, (XA (o.map (fun k => k + M))).point⟩
  have hWA : (limitRowWindowCorrespondence Z φ R C M w).PointConvergesWithin
      (fun o => (WA o).time) (fun o => (WA o).point) (∅ ∩ Ioo w 0) := hwA
  obtain ⟨N, hN⟩ :=
    IsLimitRowSlabLimit.exists_setting_restrict hlim (isLimitRowSlabLimit_subseq hZ hψ) w
  obtain ⟨hlt', hS'⟩ := hN (max N M) (le_max_left _ _)
  have hge : ∀ k, M ≤ ψ (k + max N M) := fun k =>
    (le_max_right N M).trans ((Nat.le_add_left _ _).trans (hψ.id_le _))
  let g : ℕ → ℕ := fun k => ψ (k + max N M) - M
  have hg : StrictMono g := fun i j hij => by
    have h1 := hψ (Nat.add_lt_add_right hij (max N M))
    have h2 := hge i
    have h3 := hge j
    simp only [g]
    omega
  have hidx : ∀ k, ψ (k + max N M) = g k + M := fun k => by
    have h := hge k
    simp only [g]
    omega
  obtain ⟨X', hX'0, hX'c, hX'r⟩ := thm1560_window_family_subseq C hg hidx WA hWA
  have hXR : (R.flow.restrictSpaceTimeEquiv inter_subset_right (X' none)).val = z := by
    rw [hX'0]
    rfl
  have hT := hRad.2 z w (max N M) hlt' hS' X' hXR hX'c
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hθa
  have hevT : ∀ᶠ k in atTop, ENNReal.ofReal θ ≤
      selbrSlabRadius Z R (φ (ψ (k + max N M))) (X' (some k)).point.val
        ((X' (some k)).time : ℝ) := by
    refine eventually_atTop.2 ⟨K₀, fun k hk => ?_⟩
    rw [hX'r]
    have hle : K₀ ≤ g k + M := by
      rw [← hidx]
      exact hk.trans ((Nat.le_add_right _ _).trans (hψ.id_le _))
    exact (hK₀ _ hle).le
  exact ge_of_tendsto hT hevT

/-- **`Thm1560RowSliceChartNbhdStatement`** (Bamler III, `Lem_tdrrm` (a), (g)): `r̃(q) ≥ θ`
(`thm1560_ofReal_le_slabRadius_of_eventually`), so `P(q; A, 0, 0)` is unscathed for every
`A < θ` (`thm1560SlabRadiusUnscathed`); with `ρ < ρ₁ < ρ₂ < A < ρ'`, the flow box over
`B(q, ρ₂)` (`exists_flowBox_sliceChartNbhd`) is the chart. -/
theorem thm1560RowSliceChartNbhd : Thm1560RowSliceChartNbhdStatement.{u} E := by
  intro _ _ Y Z hlim φ R C hZ hI hIn hcompat t ht θ hθ q hq a ha ρ ρ' hρ hρθ hρρ' hρ' hev
  obtain ⟨ψ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius hlim hZ
  have hqt : (thm1560Spacetime R.flow hI hIn hcompat).time q = t := hq
  subst hqt
  have hθR : ENNReal.ofReal θ ≤ Rad q.val :=
    thm1560_ofReal_le_slabRadius_of_eventually hlim hZ hRad ht ha hev
  have hRpos : 0 < Rad q.val := (ENNReal.ofReal_pos.2 hθ).trans_le hθR
  obtain ⟨Tstar, hTs, hU⟩ :=
    thm1560SlabRadiusUnscathed Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad q ht hRpos
  have hUns : ∀ A : ℝ, 0 < A → A < θ →
      (R.flow.regularPartSpacetime hI hIn hcompat).IsUnscathed q A 0 0 := by
    intro A hA hAθ
    have hAR : ENNReal.ofReal A < Rad q.val :=
      ((ENNReal.ofReal_lt_ofReal_iff hθ).2 hAθ).trans_le hθR
    refine ⟨hU.1 A hA hAR, fun y hy s hs => ?_⟩
    obtain ⟨⟨hs1, hs2⟩, hsI⟩ := hs
    have hseq : s = (R.flow.regularPartSpacetime hI hIn hcompat).time q := by linarith
    subst hseq
    refine hU.2 y hy.1 (hy.2.trans hAR) _ hsI ?_ (by linarith)
    rw [sub_self, ENNReal.ofReal_zero]
    exact ENNReal.pow_pos hRpos 2
  obtain ⟨c, hct, ε, hε, hIcc, hQ, himg, y₀, hy₀, K, hK, hKsub⟩ :=
    exists_flowBox_sliceChartNbhd hI hIn hcompat q (r := ρ + (ρ' - ρ) / 4)
      (ρ₂ := ρ + (ρ' - ρ) / 2) (A := ρ + 3 * (ρ' - ρ) / 4) (by linarith) (by linarith)
      (by linarith) (hUns _ (by linarith) (by linarith)) (hUns _ (by linarith) (by linarith))
      ((congrArg (· ∈ 𝓝 ((q : R.flow.SpaceTime).time : ℝ)) hZ.2.1).mpr (Iic_mem_nhds ht))
  refine ⟨c, hct, ε, hε, hIcc, hQ, fun z hz => ?_, y₀, hy₀, ρ + (ρ' - ρ) / 4, by linarith, K,
    hK, hKsub⟩
  have h := himg hz
  exact ⟨h.1, h.2.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩

end RicciFlow.Bamler.Structure
