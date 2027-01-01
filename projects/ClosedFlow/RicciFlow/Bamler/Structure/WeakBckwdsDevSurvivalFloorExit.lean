/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevCaptureTubeForwardChartSurvivalFloor
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusFloorProof
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusContinuityClosed
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved

/-! # The survival radius floor (3b-2a-S-F) over the floor at a first exit time

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, line
7293, with `Lem_tdrrm` (a), (c), l.4741–4746, and the worldline argument of
`Thm_limit_from_almost_cone`, lines 5826–5829.

`weakBckwdsDevCaptureTubeForwardChartSurvivalFloor_of_exit` proves the frozen
`WeakBckwdsDevCaptureTubeForwardChartSurvivalFloorStatement` (3b-2a-S-F) over one new child:

* **3b-2a-S-F-X** `WeakBckwdsDevSurvivalFloorExitStatement` (**new child**): at a first exit
  time `T ∈ (t(x), 0)` of the forward worldline of a regular point `x`, `t(x) ∈ [-2, -1]`, some
  selected radius `r̃` has `liminf_{σ ↗ T} r̃(x(σ)) > 0`.

Everything else is proved here: on `ℛ` at times in `(-3, 0)` the selected radius is positive
(`weakBckwdsDevSurvivalFloor_radPos`: the proved `thm1560SlabRadiusPos` at points of `ℛ*`, with
`ℛ ⊆ ℛ*` from the proved `limitRowRegularStar`); along a worldline `σ ↦ r̃(x(σ))` is continuous
(the proved `thm1560SlabRadiusContinuous` and the continuity of worldlines); so `r̃(x(σ))` has a
positive minimum on every compact segment of survival times. If `x` survives until `t₂`, that is
the floor; otherwise the survival times in `[t(x), t₂]` are `[t(x), T)` for the first exit time
`T`, and the child supplies the floor near `T`.

The child is **equivalent** to 3b-2a-S-F (`weakBckwdsDevSurvivalFloorExit_of_floor`), so the
reduction loses nothing; it isolates the only open content, the endpoint at a first exit time.
A further split `weakBckwdsDevSurvivalFloorExit_of_monotone` reduces it to the (stronger)
time-monotonicity `r̃(x) ≤ r̃(x(σ))` along forward worldlines
(`WeakBckwdsDevSurvivalFloorMonotoneStatement`, the staticity route of the source).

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

/-! ## Proved ingredients -/

/-- **The selected radius is positive on `ℛ` at times in `(-3, 0)`** (Bamler III, `Lem_tdrrm`
(c), l.4746): a regular point at a window time lies in `ℛ*` (`limitRowRegularStar`), where the
proved `thm1560SlabRadiusPos` applies. -/
theorem weakBckwdsDevSurvivalFloor_radPos [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < -3)
    (hS : Setting (limitRowWindow Z φ R M (-3)) (limitRowWindowCorrespondence Z φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)))
    {κ : ℕ → ℕ} {Rad : R.flow.SpaceTime → ℝ≥0∞} (hRad : Thm1560IsSlabWindowRadius Z φ R C κ Rad)
    {p : R.flow.SpaceTime} (hp : p ∈ R.flow.regularPart) (hpw : (p.time : ℝ) ∈ Ioo (-3) 0) :
    0 < Rad p :=
  thm1560SlabRadiusPos Y Z htol φ R C hZ κ Rad hRad (-3) M hlt hS
    (limitRowWindow_nontrivial (by norm_num) hlt hS) p.time.2 hpw p.point
    (limitRowRegularStar (E := E) Y Z htol φ R C hZ (-3) M hS hS.ordConnected_times
      (limitRowWindow_nontrivial (by norm_num) hlt hS) hS.regularPartsCompatible'
      (limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 M (-3) p.time.2 hpw p.point hp))

/-- **A positive continuous `[0, ∞]`-valued function has a positive floor on `[a, b]`.** -/
theorem weakBckwdsDevSurvivalFloor_compactFloor {g : ℝ → ℝ≥0∞} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ σ ∈ Icc a b, 0 < g σ) :
    ∃ r : ℝ, 0 < r ∧ ∀ σ ∈ Icc a b, ENNReal.ofReal r ≤ g σ := by
  rcases (Icc a b).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun σ hσ => by rw [he] at hσ; exact absurd hσ (notMem_empty σ)⟩
  obtain ⟨σ₀, hσ₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg
  obtain ⟨r, hr0, hrm⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (hpos σ₀ hσ₀)
  refine ⟨r, by exact_mod_cast hr0, fun σ hσ => ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact hrm.le.trans (hmin hσ)

/-! ## The child -/

variable (E) in
/-- **Child 3b-2a-S-F-X: the radius floor at a first exit time** (Bamler III, line 7293: the
limit is static on `ℛ`; `Lem_tdrrm` (a), (c), (f), l.4741–4760; compare the source gap
`CodimTwoWorldlineEndpointRadiusFloorStatementGen`, l.5826–5828). In the situation of
`WeakBckwdsDevCaptureTubeForwardChartSurvivalFloorStatement`, let a regular point `x` with
`t(x) ∈ [-2, -1]` survive on `[t(x), T)`, `t(x) < T < 0`, but not until `T`. Then some selected
radius `r̃` (`Thm1560IsSlabWindowRadius`) has a floor `r > 0` at the points `x(σ)` for the
survival times `σ` near `T`.

*Why true (route).* The limit is static on `ℛ` (`Ric = 0` by `thm1560RicciFlat_of_glueCore`
and the vanishing Ricci energy `weakBckwdsDevSurvival_ricciEnergyVanishes`), so the regular
geometry around `x(σ)` is the time translate of that around `x`, and `r̃(x(σ)) = r̃(x) > 0`
(`WeakBckwdsDevSurvivalFloorMonotoneStatement`, `weakBckwdsDevSurvivalFloorExit_of_monotone`);
in the a posteriori model no worldline of `ℛ` has a finite exit time and the statement is
vacuous. The content is that `r̃` does not degenerate as a worldline approaches a first exit
time, as `Lem_tdrrm` (f) (`|∂_𝔱 r̃²| ≤ C`) alone would allow.

*Refute verdict.* Not stronger than its parent: it is equivalent to 3b-2a-S-F
(`weakBckwdsDevSurvivalFloorExit_of_floor` and
`weakBckwdsDevCaptureTubeForwardChartSurvivalFloor_of_exit`). No trivial witness: `Rad` must be
a selected radius and `r > 0`. Junk values: `survivalPoint x σ` is read only at survival
times. -/
def WeakBckwdsDevSurvivalFloorExitStatement : Prop :=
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
      ∀ T : ℝ, ((x : R.flow.SpaceTime).time : ℝ) < T → T < 0 →
      Ico ((x : R.flow.SpaceTime).time : ℝ) T ⊆
        (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      T ∉ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      ∃ (κ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞),
        Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) φ R C κ Rad ∧
        ∃ r : ℝ, 0 < r ∧ ∀ᶠ σ in 𝓝 T,
          σ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
          ENNReal.ofReal r ≤
            Rad ((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val

/-! ## The closure -/

/-- **3b-2a-S-F over the first-exit floor 3b-2a-S-F-X.** On a compact segment of survival times
the selected radius is continuous and positive along the worldline, so it has a positive
minimum; if `x` does not survive until `t₂`, the survival times in `[t(x), t₂]` are
`[t(x), T)` for a first exit time `T`, and the child gives the floor near `T`. Conditional on
3b-2a-S-F-X. -/
theorem weakBckwdsDevCaptureTubeForwardChartSurvivalFloor_of_exit
    (hex : WeakBckwdsDevSurvivalFloorExitStatement.{u} E) :
    WeakBckwdsDevCaptureTubeForwardChartSurvivalFloorStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat x hxt t₂
    ht₂
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  set 𝓢 := R.flow.regularPartSpacetime hI hIn hcompat with h𝓢
  set t₀ : ℝ := ((x : R.flow.SpaceTime).time : ℝ) with ht₀
  have ht : t₀ ∈ 𝓢.survivalTimes x := by
    have h0 := 𝓢.time_mem_survivalTimes x
    rwa [regularPartSpacetime_time] at h0
  have hopen : ∀ σ ∈ 𝓢.survivalTimes x, σ < 0 → 𝓢.survivalTimes x ∈ 𝓝 σ :=
    fun σ hσ hσ0 => survivalTimes_mem_nhds_of_mem hσ (by rw [hlim.2.1]; exact Iic_mem_nhds hσ0)
  -- the floor on compact segments of survival times, for every selected radius
  have hcpt : ∀ (κ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞),
      Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) φ R C κ Rad →
      ∀ b : ℝ, b < 0 → Icc t₀ b ⊆ 𝓢.survivalTimes x →
      ∃ r : ℝ, 0 < r ∧ ∀ σ ∈ Icc t₀ b, ENNReal.ofReal r ≤ Rad (𝓢.survivalPoint x σ).val := by
    intro κ Rad hRad b hb hsub
    have htime : ∀ σ ∈ Icc t₀ b, (((𝓢.survivalPoint x σ).val.time : ℝ)) = σ := by
      intro σ hσ
      have h1 := 𝓢.time_survivalPoint (hsub hσ)
      rwa [regularPartSpacetime_time] at h1
    have hw : ContinuousOn (fun σ => (𝓢.survivalPoint x σ).val) (Icc t₀ b) :=
      continuous_subtype_val.comp_continuousOn
        ((𝓢.isWorldlineOn_survivalPoint_survivalTimes x).continuousOn.mono hsub)
    have hRc := thm1560SlabRadiusContinuous Y (weakBckwdsDevSlabRows h L hξ hD) htol φ R C hlim
      κ Rad hRad
    refine weakBckwdsDevSurvivalFloor_compactFloor
      (hRc.comp hw fun σ hσ => ?_) fun σ hσ => ?_
    · change (((𝓢.survivalPoint x σ).val.time : ℝ)) < 0
      rw [htime σ hσ]
      linarith [hσ.2]
    · refine weakBckwdsDevSurvivalFloor_radPos htol hlim hlt hS hRad (𝓢.survivalPoint x σ).2 ?_
      rw [htime σ hσ]
      exact ⟨by linarith [hσ.1, hxt.1], by linarith [hσ.2]⟩
  by_cases hall : ∀ T, t₀ < T → T ≤ t₂ → Ico t₀ T ⊆ 𝓢.survivalTimes x →
      T ∉ 𝓢.survivalTimes x → False
  · have hsub : Icc t₀ t₂ ⊆ 𝓢.survivalTimes x := by
      intro σ hσ
      by_contra hσS
      refine hσS (mem_of_no_first_exit ht hopen hσ.1 (by linarith [hσ.2, ht₂.2]) ?_)
      intro T hT1 hT0 hIco hTS
      rcases le_or_gt T t₂ with hT | hT
      · exact hall T hT1 hT hIco hTS
      · exact hσS (hIco ⟨hσ.1, by linarith [hσ.2]⟩)
    obtain ⟨κ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius htol hlim
    obtain ⟨r, hr, hfl⟩ := hcpt κ Rad hRad t₂ ht₂.2 hsub
    exact ⟨κ, Rad, hRad, r, hr, fun σ hσ _ => hfl σ hσ⟩
  obtain ⟨T, hT1, hT2, hIco, hTS⟩ : ∃ T, t₀ < T ∧ T ≤ t₂ ∧ Ico t₀ T ⊆ 𝓢.survivalTimes x ∧
      T ∉ 𝓢.survivalTimes x := by
    by_contra hne
    exact hall fun T h1 h2 h3 h4 => hne ⟨T, h1, h2, h3, h4⟩
  obtain ⟨κ, Rad, hRad, r, hr, hev⟩ := hex n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim
    M hlt hS hI hIn hcompat x hxt T hT1 (by linarith [ht₂.2]) hIco hTS
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
  obtain ⟨r₁, hr₁, hfl₁⟩ := hcpt κ Rad hRad (T - δ / 2) (by linarith [ht₂.2])
    (fun σ hσ => hIco ⟨hσ.1, by linarith [hσ.2]⟩)
  refine ⟨κ, Rad, hRad, min r r₁, lt_min hr hr₁, fun σ hσ hσS => ?_⟩
  have hσT : σ < T := by
    by_contra hle
    exact hTS ((𝓢.ordConnected_survivalTimes x).out ht hσS ⟨hT1.le, not_lt.1 hle⟩)
  rcases le_or_gt σ (T - δ / 2) with hσb | hσb
  · exact (ENNReal.ofReal_le_ofReal (min_le_right r r₁)).trans (hfl₁ σ ⟨hσ.1, hσb⟩)
  · refine (ENNReal.ofReal_le_ofReal (min_le_left r r₁)).trans (hball ?_ hσS)
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩

/-- **3b-2a-S-F-X is no stronger than 3b-2a-S-F**: the floor for `t₂ = max T (-1/2)` gives the
floor near a first exit time `T`, since survival times near `T` lie in `[t(x), T)`. -/
theorem weakBckwdsDevSurvivalFloorExit_of_floor
    (hfl : WeakBckwdsDevCaptureTubeForwardChartSurvivalFloorStatement.{u} E) :
    WeakBckwdsDevSurvivalFloorExitStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat x hxt T hT1
    hT0 hIco hTS
  set 𝓢 := R.flow.regularPartSpacetime hI hIn hcompat with h𝓢
  have ht : ((x : R.flow.SpaceTime).time : ℝ) ∈ 𝓢.survivalTimes x := by
    have h0 := 𝓢.time_mem_survivalTimes x
    rwa [regularPartSpacetime_time] at h0
  obtain ⟨κ, Rad, hRad, r, hr, hfloor⟩ := hfl n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim
    M hlt hS hI hIn hcompat x hxt (max T (-1 / 2))
    ⟨lt_max_of_lt_right (by norm_num), max_lt hT0 (by norm_num)⟩
  refine ⟨κ, Rad, hRad, r, hr, ?_⟩
  filter_upwards [Ioi_mem_nhds hT1] with σ hσ hσS
  have hσT : σ < T := by
    by_contra hle
    exact hTS ((𝓢.ordConnected_survivalTimes x).out ht hσS ⟨hT1.le, not_lt.1 hle⟩)
  exact hfloor σ ⟨le_of_lt hσ, (le_max_left T _).trans' hσT.le⟩ hσS

/-! ## A further split: monotonicity along forward worldlines -/

variable (E) in
/-- **Child 3b-2a-S-F-M: the selected radius does not decrease along forward worldlines**
(Bamler III, line 7293: the limit is static on `ℛ`; `Lem_tdrrm` (a), l.4743). In the situation
of `WeakBckwdsDevSurvivalFloorExitStatement`, for every selected radius `r̃`
(`Thm1560IsSlabWindowRadius`) and every regular `x` with `t(x) ∈ [-2, -1]`,
`r̃(x) ≤ r̃(x(σ))` for every survival time `σ ∈ [t(x), 0)` of `x`.

*Why true (route).* On `ℛ` the limit is Ricci flat with vanishing Ricci energy, so `∂_𝔱` acts
by isometries of the regular part and the parabolic neighbourhoods of `x(σ)` are time translates
of those of `x`; the row curvature radii at points converging to `x(σ)` and to `x` then have the
same limit (`r̃(x(σ)) = r̃(x)`), provided the rows' curvature near time `0` does not reach back
into `P(x(σ); r̃(x))` (pseudolocality from the static regular region). It is stronger than
3b-2a-S-F-X (`weakBckwdsDevSurvivalFloorExit_of_monotone`) and its size is beyond 400 lines
(it is the staticity of `r̃`, not only of the metric).

*Refute verdict.* Exact for static flat rows (`r̃ = ∞`) and for the static flat cone
(`r̃(x(σ)) ≈ c · dist(x, axis)` independent of `σ`). It is a claim about every selected radius,
and its failure would need curvature of the rows near the pole time `0` within distance
`r̃(x)` of the worldline while the limit is regular and static there, which pseudolocality from
the earlier static times is expected to exclude; not proved. -/
def WeakBckwdsDevSurvivalFloorMonotoneStatement : Prop :=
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
    ∀ (κ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞),
      Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) φ R C κ Rad →
    ∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
      ∀ σ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x,
        ((x : R.flow.SpaceTime).time : ℝ) ≤ σ → σ < 0 →
        Rad x.val ≤ Rad ((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val

/-- **3b-2a-S-F-X over the monotonicity 3b-2a-S-F-M**: `r̃(x) > 0`
(`weakBckwdsDevSurvivalFloor_radPos`), so any `r` with `0 < r < r̃(x)` is a floor at every
survival time in `(t(x), 0)`. Conditional on 3b-2a-S-F-M. -/
theorem weakBckwdsDevSurvivalFloorExit_of_monotone
    (hmono : WeakBckwdsDevSurvivalFloorMonotoneStatement.{u} E) :
    WeakBckwdsDevSurvivalFloorExitStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat x hxt T hT1
    hT0 _ _
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨κ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius htol hlim
  have hpos : 0 < Rad x.val :=
    weakBckwdsDevSurvivalFloor_radPos htol hlim hlt hS hRad x.2
      ⟨by linarith [hxt.1], by linarith [hxt.2]⟩
  obtain ⟨r, hr0, hrx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpos
  refine ⟨κ, Rad, hRad, r, by exact_mod_cast hr0, ?_⟩
  filter_upwards [Ioo_mem_nhds hT1 hT0] with σ hσ hσS
  rw [ENNReal.ofReal_coe_nnreal]
  exact hrx.le.trans (hmono n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn
    hcompat κ Rad hRad x hxt σ hσS hσ.1.le hσ.2)

end RicciFlow.Bamler.Structure
