/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevCaptureTubeChildren
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof
import RicciFlow.Bamler.MetricFlow.RegularChartOpenUnscathed
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.Spacetime.FlowBox
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Analysis.Heat.InitialRegularityDischarge
import DifferentialGeometry.Geometry.Metric.Distance.Neighborhood

/-! # Child 3b-2a (forward chart) over the forward survival of one worldline

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, line
7293 (the limit is static on `ℛ`); Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definitions
9.3, 9.6, 9.11 and Theorem 9.12 (journal numbering).

`weakBckwdsDevCaptureTubeForwardChart_of_survival` proves the frozen
`WeakBckwdsDevCaptureTubeForwardChartStatement` (3b-2a, `WeakBckwdsDevCaptureTubeChildren.lean`)
over one open child:

* **3b-2a-S** `WeakBckwdsDevCaptureTubeForwardChartSurvivalStatement` (**forward survival of a
  regular worldline**): in the regular part `ℛ` of the limit, read as a Ricci flow spacetime, a
  regular point at a time in `[-2, -1]` survives until every time `t₂ ∈ (-1, 0)`.

The rest is proved, from the regular point alone:

1. `R.flow` is `H`-concentrated (`IsLimitRowSlabLimit`), so its regular charts are compatible
   (`transitionsTimeIndependent_of_isHConcentrated` with the proved `localInitialRegularity`) and
   `ℛ` is the Ricci flow spacetime `regularPartSpacetime`.
2. A regular chart `c` at `y₀ = c(q, t₀)` is open in time about `t₀ < 0`; a chart ball
   `B_{g'_{t₀}}(q, ρ)` with compact closure lies in the open set of chart points that survive to
   `t₂/2` (`isOpen_setOf_mem_survivalTimes`, survival of `y₀` by 3b-2a-S).
3. `P°(y₀; ρ/2, -ε, ε)` is unscathed (`isOpenUnscathed_toRegularPartChart`), and the slice ball
   `B(y₀, ρ/2)` lies in the image of the chart ball (`sliceBall_subset_image_riemannianBallOf`),
   so every point of `B(y₀, ρ/4)` survives on `[t₀ - ε/2, t₂/2]` (the survival times form an
   interval): `P(y₀; ρ/4, -ε/2, t₂/2 - t₀)` is unscathed.
4. The flow-box chart over it (`RegularChart.exists_isChartOver_of_isUnscathed`) has times
   containing `(t₀ - ε/2, t₂/2) ⊇ [t₀ - ε/4, t₂]` and passes through `y₀` at `t₀`.

No `Thm214Nash`, `hBoot`, `Box210`, `NoncollapsedRFLimit*` consumer of `hBoot`, all-`φ` or
all-`Δ` hypothesis, and no `ℛ = ℛ*` hypothesis, is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child 3b-2a-S: forward survival of a regular worldline** (Bamler III, line 7293: the limit
is static on `ℛ`; Bamler II Definitions 9.3, 9.11, Theorem 9.12(a)). In the situation of
`WeakBckwdsDevCaptureTubeForwardChartStatement`, for any proofs `hI`, `hIn`, `hcompat` that make
the regular part `ℛ` of `R.flow` a Ricci flow spacetime: every regular point `x` at a time in
`[-2, -1]` survives in `ℛ` (along `∂_t`) until every time `t₂ ∈ (-1, 0)`.

*Why true (route).* The limit is static on `ℛ` (Bamler III, `Thm_limit_from_almost_cone` through
the `εᵢ`-static rows on slabs of length `Dᵢ → ∞`; Ricci flat by
`thm1560RicciFlat_of_localCharts_closed` with `limitRowLocalChartsAlong_glue`), so
`ℛ_{<0} = ℛ_{-1} × (-∞, 0)` with time-independent metric and the integral curve of `∂_t` through
`x` runs in `ℛ` up to `0⁻`. A route inside the repository: the curvature-scale radius `r̃` is
constant along worldlines of a static `ℛ` (`Thm1560SlabRadiusTimeStatement` gives the Lipschitz
bound; staticity the vanishing), and Theorem 9.24 in the form of the proved
`thm1560SlabRadiusFiniteUnscathed` (death clause) excludes death at a time where `r̃` stays
bounded below, with the compact superlevel sets of `Thm1560SlabRadiusSuperlevelStatement` giving
the limit point. Size: beyond 400 lines; it is the static-limit content of 3b-2a.

*Refute verdict.* Not vacuous: static flat rows (flat tori), `R` the static flat limit, every
point survives to every negative time. No trivial witness: `t₂ > t(x)`, so survival is not the
reflexive `t(x) ∈ I'_x`. Junk values: `survivalTimes` is a set, no junk point is read. Without the
static rows the claim fails (a regular worldline can die forwards, Bamler II, example after
Theorem 9.58). The binders `hI`, `hIn`, `hcompat` are proofs of propositions, so quantifying over
them adds no strength. -/
def WeakBckwdsDevCaptureTubeForwardChartSurvivalStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
      (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
    ∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
      ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 →
        t₂ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x

/-! ## The closure -/

/-- **3b-2a over the forward survival child 3b-2a-S.** About a regular point `y₀ = c(q, t₀)`, a
compact chart ball inside the open survival domain to `t₂/2` gives an unscathed
`P(y₀; ρ/4, -ε/2, t₂/2 - t₀)` in `ℛ`; its flow-box chart has times containing `[t₀ - ε/4, t₂]` in
their interior. Conditional on 3b-2a-S. -/
theorem weakBckwdsDevCaptureTubeForwardChart_of_survival
    (hsv : WeakBckwdsDevCaptureTubeForwardChartSurvivalStatement.{u} E) :
    WeakBckwdsDevCaptureTubeForwardChartStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS y₀ hreg hy₀t t₂ ht₂
  have hRt : R.times = Iic 0 := hlim.2.1
  have hI : R.times.OrdConnected := by
    rw [hRt]
    exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hRt]
    exact ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num⟩
  have hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  set 𝓢 := R.flow.regularPartSpacetime hI hIn hcompat
  set x : R.flow.regularPart := ⟨y₀, hreg⟩
  set t₂' : ℝ := t₂ / 2 with ht₂'
  have ht₂'m : t₂' ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [ht₂.1, ht₂'], by linarith [ht₂.2, ht₂']⟩
  have hsurv : t₂' ∈ 𝓢.survivalTimes x :=
    hsv n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat x hy₀t t₂'
      ht₂'m
  -- the regular chart at `y₀`
  obtain ⟨c, hcn, hyr⟩ := id hreg
  obtain ⟨⟨q, s₀⟩, hp⟩ : ∃ p : c.Carrier × c.openTimes, c.toRegularPartChart p = x :=
    c.mem_range_toRegularPartChart (x := x) hcn hyr
  have hpt : (s₀ : ℝ) = (y₀.time : ℝ) :=
    congrArg (fun z : R.flow.regularPart => ((z : R.flow.SpaceTime).time : ℝ)) hp
  have ht0 : (y₀.time : ℝ) < 0 := by linarith [hy₀t.2]
  -- a time window of the chart about `t₀`
  have hon : c.openTimes ∈ 𝓝 (s₀ : ℝ) := by
    have h0 := c.openTimes_mem_nhdsWithin _ s₀.2
    have hRn : R.times ∈ 𝓝 (s₀ : ℝ) :=
      mem_of_superset (Iic_mem_nhds (by rw [hpt]; exact ht0)) fun r hr => by
        rw [hRt]
        exact hr
    rwa [nhdsWithin_eq_nhds.2 hRn] at h0
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.1 hon
  have hwin : Ioo ((s₀ : ℝ) - ε₀) ((s₀ : ℝ) + ε₀) ⊆ c.openTimes := by
    rw [← Real.ball_eq_Ioo]
    exact hball₀
  -- the open survival domain, read in the chart
  let g : c.Carrier → 𝓢.slice (s₀ : ℝ) := fun w =>
    ⟨c.toRegularPartChart (w, s₀), rfl⟩
  have hg : Continuous g :=
    (c.toRegularPartChart.continuous.comp (Continuous.prodMk_left s₀)).subtype_mk _
  have hO := RicciFlowSpacetime.isOpen_setOf_mem_survivalTimes (𝓢 := 𝓢) (s₀ : ℝ) t₂'
  have hgq : g q ∈ {w : 𝓢.slice (s₀ : ℝ) | t₂' ∈ 𝓢.survivalTimes w} := by
    exact (congrArg (fun z : R.flow.regularPart => t₂' ∈ 𝓢.survivalTimes z) hp).mpr hsurv
  have hpre : g ⁻¹' {w : 𝓢.slice (s₀ : ℝ) | t₂' ∈ 𝓢.survivalTimes w} ∈ 𝓝 q :=
    (hO.preimage hg).mem_nhds hgq
  have : LocallyCompactSpace c.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds q
  obtain ⟨ρ, hρ, hballρ⟩ :=
    exists_riemannianBallOf_subset_of_mem_nhds (c.metric (s₀ : ℝ)) q (inter_mem hpre hKn)
  have hcK : IsCompact (closure (riemannianBallOf (c.metric (s₀ : ℝ)) q ρ)) :=
    hKc.of_isClosed_subset isClosed_closure
      (closure_minimal (hballρ.trans inter_subset_right) hKc.isClosed)
  -- the open parabolic neighbourhood and the capture of the slice ball
  have hx' : c.toRegularPartChart (q, ⟨(s₀ : ℝ), s₀.2⟩) = x := hp
  have hOU := RegularChart.isOpenUnscathed_toRegularPartChart hI hIn hcompat c q s₀.2
    (half_pos hρ) hε₀ hε₀ (by rwa [show 2 * (ρ / 2) = ρ by ring]) hwin
  have hcap := RegularChart.sliceBall_subset_image_riemannianBallOf hI hIn hcompat c q s₀.2
    hρ hcK
  rw [hx'] at hOU hcap
  have htx : 𝓢.time x = (s₀ : ℝ) := hpt.symm
  -- the unscathed parabolic neighbourhood
  have hU : 𝓢.IsUnscathed x (ρ / 4) (ε₀ / 2) (t₂' - 𝓢.time x) := by
    refine ⟨hOU.1 (ρ / 4) (by linarith), fun z hz s hs => ?_⟩
    have hz2 : z ∈ 𝓢.sliceBall x (ρ / 2) :=
      RicciFlowSpacetime.sliceBall_mono (𝓢 := 𝓢) x (by linarith) hz
    have hnear := hOU.2 z hz2
    obtain ⟨w, hw, hwz⟩ := hcap hz2
    have hfar : t₂' ∈ 𝓢.survivalTimes z := by
      have h1 := (hballρ hw).1
      change t₂' ∈ 𝓢.survivalTimes (c.toRegularPartChart (w, s₀)) at h1
      rw [← hwz]
      exact h1
    have hzt : 𝓢.time z = 𝓢.time x := hz.1
    have hself : 𝓢.time z ∈ 𝓢.survivalTimes z := 𝓢.time_mem_survivalTimes z
    obtain ⟨⟨hs1, hs2⟩, hsI⟩ := hs
    rcases le_or_gt s (𝓢.time x) with hsx | hsx
    · refine hnear ⟨⟨?_, ?_⟩, hsI⟩
      · change 𝓢.time x - ε₀ < s
        linarith
      · change s < 𝓢.time x + ε₀
        linarith
    · exact (RicciFlowSpacetime.ordConnected_survivalTimes (𝓢 := 𝓢) z).out hself hfar
        ⟨by rw [hzt]; exact hsx.le, by linarith⟩
  -- the flow-box chart over it
  obtain ⟨c₂, w₂, hc₂⟩ := RegularChart.exists_isChartOver_of_isUnscathed hI hIn hcompat x
    (by linarith : (0 : ℝ) < ρ / 4) (by linarith : (0 : ℝ) ≤ ε₀ / 2)
    (by rw [htx, hpt]; linarith [ht₂.1, hy₀t.2, ht₂'] : (0 : ℝ) ≤ t₂' - 𝓢.time x) hU
  have hsub : Ioo ((y₀.time : ℝ) - ε₀ / 2) t₂' ⊆ c₂.times := by
    intro s hs
    refine hc₂.window ⟨⟨hs.1, ?_⟩, ?_⟩
    · change s < 𝓢.time x + (t₂' - 𝓢.time x)
      linarith [hs.2]
    · rw [hRt]
      exact mem_Iic.2 (by linarith [hs.2, ht₂'m.2])
  refine ⟨c₂, w₂, (y₀.time : ℝ) - ε₀ / 4, hc₂.time_mem, by linarith, ?_, hc₂.apply_eq.symm⟩
  intro s hs
  exact (isOpen_Ioo.subset_interior_iff.2 hsub)
    ⟨by linarith [hs.1], by linarith [hs.2, ht₂.2, ht₂']⟩

/-- **3b over children 3b-1 and 3b-2a-S.** `WeakBckwdsDevForwardSlabCaptureStatement` from the
slice child 3b-1 and the forward survival child 3b-2a-S. Conditional on both. -/
theorem weakBckwdsDevForwardSlabCapture_of_slice_survival
    (hsl : WeakBckwdsDevCaptureSliceStatement.{u} E)
    (hsv : WeakBckwdsDevCaptureTubeForwardChartSurvivalStatement.{u} E) :
    WeakBckwdsDevForwardSlabCaptureStatement.{u} E :=
  weakBckwdsDevForwardSlabCapture_of_slice_forwardChart hsl
    (weakBckwdsDevCaptureTubeForwardChart_of_survival hsv)

end RicciFlow.Bamler.Structure
