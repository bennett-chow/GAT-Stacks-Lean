/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevCaptureTubeForwardChart
import RicciFlow.Bamler.Structure.CodimTwoWorldlineEndpointReplacement
import RicciFlow.Bamler.Structure.Thm1560RegularSliceNonCircular
import RicciFlow.Bamler.Structure.Thm1560SurvivalLeavesProof
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed

/-! # Child 3b-2a-S (forward survival) over a radius floor and the kernel identity

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, line
7293 (the limit is static on `ℛ`), with the worldline argument of `Thm_limit_from_almost_cone`,
lines 5826–5829, and `Lem_tdrrm` (g), lines 4752–4760.

**The `Setting` slot.** In `Setting P C J H` (`SmoothConvergence.lean`) the third explicit
argument `J` is the set of times at which the convergence is *time-wise*
(`converges : ConvergesWithinOnCompacts P C J`, and `terminal` asks `t_max ∈ J`). It is not the
singular set. The frozen statements pass `J = ∅ ∩ Ioo (-3) 0 = ∅`: convergence on compact time
intervals only, with no time-wise clause. It says nothing about the singular set, so the window
smooth set does not give survival by itself.

`weakBckwdsDevCaptureTubeForwardChartSurvival_of_floor` proves the frozen
`WeakBckwdsDevCaptureTubeForwardChartSurvivalStatement` (3b-2a-S) over:

* **3b-2a-S-F** `WeakBckwdsDevCaptureTubeForwardChartSurvivalFloorStatement` (**new child**,
  the radius floor): along the forward worldline of a regular point `x`, `t(x) ∈ [-2, -1]`, up
  to a time `t₂ ∈ (-1, 0)`, a selected radius `r̃` (`Thm1560IsSlabWindowRadius`) is bounded
  below by some `r > 0`;
* the existing open node `Thm1560KernelIdentityStatement E` (Theorem 15.60 (2),
  `eq_K_dt_invariant`; open upstream over `Thm1560RowTranslationAsymptoticStatement`).

The rest is proved: the Ricci energy of the rows vanishes (`(εᵢ, 1)`-static rows,
`weakBckwdsDevSurvival_ricciEnergyVanishes`); at a first exit time `T`, the floor and the proved
death clause `thm1560SlabRadiusDeath` make every later kernel vanish along the worldline, which the
proved `thm1560NoEarlyDeath_of_translation thm1560KernelTranslation` excludes, with
`Ric = 0` from the proved gluing core (`thm1560RicciFlat_of_glueCore`).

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

/-! ## Hypothesis (B) for the rows -/

/-- **The Ricci energy of the limit rows vanishes** (hypothesis (B) of Theorem 15.60): the rows
are `(εᵢ, 1)`-static (`IsScaleNormalizedAlmostStatic` at radius `1`) with `εᵢ → 0`, so for
`t₂ < 0` and large `i` the slab `[Tᵢ + t₁, Tᵢ + t₂]` lies in the static band
`[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]`, on which the energy is at most `εᵢ`. -/
theorem weakBckwdsDevSurvival_ricciEnergyVanishes {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) {t : ℕ → ℝ}
    (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) :
    Thm1560RicciEnergyVanishes (weakBckwdsDevSlabRows h L hξ hD) := by
  set h' := h.comp (L.strictMono.comp hξ).tendsto_atTop
  intro t₁ t₂ ht₂
  set δ : ℝ := min (-t₂) (1 / (|t₁| + 1))
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hev : ∀ᶠ i in atTop, ε (L.subsequence (ξ i)) < δ :=
    h'.tolerance_tendsto.eventually (gt_mem_nhds hδ0)
  have hup : Tendsto (fun i => ENNReal.ofReal (ε (L.subsequence (ξ i)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h'.tolerance_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with i hi
  have hA := h'.static i
  have hε0 : 0 < ε (L.subsequence (ξ i)) := hA.epsilon_pos
  have hε2 : ε (L.subsequence (ξ i)) ≤ -t₂ := hi.le.trans (min_le_left _ _)
  have hε1 : ε (L.subsequence (ξ i)) ≤ 1 / (|t₁| + 1) := hi.le.trans (min_le_right _ _)
  have hinv : |t₁| + 1 ≤ (ε (L.subsequence (ξ i)))⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hε0]
    simpa using hε1
  have hsub : Icc ((X (L.subsequence (ξ i))).time + t₁) ((X (L.subsequence (ξ i))).time + t₂) ⊆
      Icc (splittingStart (X (L.subsequence (ξ i))).time (ε (L.subsequence (ξ i))) 1)
        (splittingEnd (X (L.subsequence (ξ i))).time (ε (L.subsequence (ξ i))) 1) := by
    apply Icc_subset_Icc
    · simp only [splittingStart, one_pow, mul_one]
      have := neg_abs_le t₁
      linarith
    · simp only [splittingEnd, one_pow, mul_one]
      linarith
  have hE := hA.ricci_energy
  simp only [staticRicciEnergy, one_pow, ENNReal.ofReal_one, one_mul] at hE
  exact (lintegral_mono_set hsub).trans hE

/-! ## The child -/

variable (E) in
/-- **Child 3b-2a-S-F: a radius floor along forward worldlines** (Bamler III, line 7293: the
limit is static on `ℛ`; `Lem_tdrrm` (a), (c), (f), l.4740–4760). In the situation of
`WeakBckwdsDevCaptureTubeForwardChartSurvivalStatement`, for a regular point `x` with
`t(x) ∈ [-2, -1]` and `t₂ ∈ (-1, 0)`, some selected radius `r̃` of `Lem_tdrrm` (a)
(`Thm1560IsSlabWindowRadius` for the limit rows) has a floor `r > 0` at every point `x(σ)` of
the forward worldline of `x` with `σ ∈ [t(x), t₂]` (wherever `x` survives until `σ`).

*Why true (route).* The limit is static on `ℛ` (the rows are `(εᵢ, 1)`-static on slabs of length
`Dᵢ → ∞`; `Ric = 0` by `thm1560RicciFlat_of_glueCore`, and `∂_t g = 0` along `∂_t`), so the
parabolic neighbourhoods of `x(σ)` in `ℛ` are time translates of those of `x`, and the row
curvature radii at points converging to `x(σ)` and to `x` have the same limit: `r̃` is constant
along the worldline, and `r̃(x) > 0` (`thm1560SlabRadiusPos`, `x ∈ ℛ*` at window times by
`limitRowRegularStar`). The content is that `r̃` does not degenerate as the worldline runs
forward: if `x` survives until `t₂`, the floor already follows from the positivity and the
continuity of `r̃` on the compact segment `x([t(x), t₂])`; the floor is used only at a first exit
time `T ≤ t₂`, where it shows that the worldline would run into `T` within its own parabolic
scale. Size: the time-translation invariance of `r̃` is beyond 400 lines; a further split is
`r̃(x(σ)) = r̃(x)` (staticity) plus the proved positivity.

*Refute verdict.* Not vacuous: static flat rows (flat tori), `R` the static flat limit, every
point survives to every negative time and `r̃ = ∞`; on the static flat cone limit
`r̃(x(σ)) ≈ c · dist(x, axis)` is constant in `σ`. No trivial witness: `Rad` must be a selected
radius (a limit of row curvature radii), not an arbitrary function, and `r > 0`. Junk values:
`survivalPoint x σ` is read only at survival times `σ`. `t₂ < 0` keeps the segment away from the
singleton slice at `0`. -/
def WeakBckwdsDevCaptureTubeForwardChartSurvivalFloorStatement : Prop :=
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
      ∃ (κ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞),
        Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) φ R C κ Rad ∧
        ∃ r : ℝ, 0 < r ∧ ∀ σ ∈ Icc ((x : R.flow.SpaceTime).time : ℝ) t₂,
          σ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
          ENNReal.ofReal r ≤
            Rad ((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val

/-! ## The closure -/

/-- **3b-2a-S over the radius floor 3b-2a-S-F and the kernel identity.** If `x` first fails to
survive at `T ∈ (t(x), 0)`, the floor (for `max t₂ T ∈ (-1, 0)`) gives `r̃(x(σ)) ≥ r` at
`σ = T - η`, `η < min(r², T - t(x))`; `x(σ)` survives on `[σ, T)` but not until `T`, with
`T - σ < r²`, so the death clause `thm1560SlabRadiusDeath` makes every later kernel vanish along
the worldline, which `thm1560NoEarlyDeath_of_translation` excludes (with the proved Ricci
flatness and Ricci energy vanishing). Conditional on 3b-2a-S-F and
`Thm1560KernelIdentityStatement`. -/
theorem weakBckwdsDevCaptureTubeForwardChartSurvival_of_floor
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hfl : WeakBckwdsDevCaptureTubeForwardChartSurvivalFloorStatement.{u} E) :
    WeakBckwdsDevCaptureTubeForwardChartSurvivalStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat x hxt t₂
    ht₂
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hB := weakBckwdsDevSurvival_ricciEnergyVanishes h L hξ hD
  set 𝓢 := R.flow.regularPartSpacetime hI hIn hcompat
  have ht : ((x : R.flow.SpaceTime).time : ℝ) ∈ 𝓢.survivalTimes x := by
    have h0 := 𝓢.time_mem_survivalTimes x
    rwa [regularPartSpacetime_time] at h0
  refine mem_of_no_first_exit ht
    (fun σ hσ hσ0 => survivalTimes_mem_nhds_of_mem hσ
      (by rw [hlim.2.1]; exact Iic_mem_nhds hσ0)) (by linarith [hxt.2, ht₂.1]) ht₂.2 ?_
  intro T hxT hT0 hIco hTS
  obtain ⟨κ, Rad, hRad, r, hr, hfloor⟩ := hfl n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim
    M hlt hS hI hIn hcompat x hxt (max t₂ T) ⟨lt_max_of_lt_left ht₂.1, max_lt ht₂.2 hT0⟩
  set η : ℝ := min (r ^ 2) (T - ((x : R.flow.SpaceTime).time : ℝ)) / 2 with hηdef
  have hη0 : 0 < η := by
    have : 0 < min (r ^ 2) (T - ((x : R.flow.SpaceTime).time : ℝ)) :=
      lt_min (by positivity) (by linarith)
    positivity
  have hη2 : η < r ^ 2 := by
    have := min_le_left (r ^ 2) (T - ((x : R.flow.SpaceTime).time : ℝ))
    have : 0 < r ^ 2 := by positivity
    linarith
  have hη3 : η < T - ((x : R.flow.SpaceTime).time : ℝ) := by
    have := min_le_right (r ^ 2) (T - ((x : R.flow.SpaceTime).time : ℝ))
    linarith
  have hσI : T - η ∈ Ico ((x : R.flow.SpaceTime).time : ℝ) T := ⟨by linarith, by linarith⟩
  have hσS : T - η ∈ 𝓢.survivalTimes x := hIco hσI
  have hσR : ENNReal.ofReal r ≤ Rad (𝓢.survivalPoint x (T - η)).val :=
    hfloor (T - η) ⟨hσI.1, le_max_of_le_right hσI.2.le⟩ hσS
  set z := 𝓢.survivalPoint x (T - η)
  have hzt : ((z : R.flow.SpaceTime).time : ℝ) = T - η := by
    have h1 := 𝓢.time_survivalPoint hσS
    rwa [regularPartSpacetime_time] at h1
  have hIcoz : Ico ((z : R.flow.SpaceTime).time : ℝ) T ⊆ 𝓢.survivalTimes z := by
    intro s hs
    obtain ⟨w, hw⟩ := hIco ⟨by linarith [hs.1, hσI.1], hs.2⟩
    exact (survivesTo_survivalPoint_of_survivesTo hσS hw).mem_survivalTimes
  have hTSz : T ∉ 𝓢.survivalTimes z := fun h1 => hTS (thm1560_survivalTimes_subset hσS h1)
  have hvan : ∀ x'' : R.flow.SpaceTime, T < (x''.time : ℝ) → (x''.time : ℝ) < 0 →
      (thm1560Spacetime R.flow hI hIn hcompat).SupTendstoZero {x} T
        (fun w => R.flow.regularPartHeatKernel x'' w) := by
    intro x'' hx''1 hx''2
    have hDth := thm1560SlabRadiusDeath Y (weakBckwdsDevSlabRows h L hξ hD) htol φ R C hlim hI
      hIn hcompat κ Rad hRad z r T hr hσR (by rw [hzt]; exact hσI.2) hT0
      (by rw [hzt]; linarith) hIcoz hTSz x'' hx''1 hx''2
    intro ε' hε'
    obtain ⟨δ', hδ', hh⟩ := hDth ε' hε'
    refine ⟨δ', hδ', fun s hsT w hw v hv => ?_⟩
    rw [mem_singleton_iff] at hw
    subst hw
    exact hh s hsT z (mem_singleton z) v (survivesTo_survivalPoint_of_survivesTo hσS hv)
  exact thm1560NoEarlyDeath_of_translation thm1560KernelTranslation
    (thm1560RicciFlat_of_glueCore limitRowGlueMapsCoreTendsto') hK Y
    (weakBckwdsDevSlabRows h L hξ hD) htol hB φ R C hlim hI hIn hcompat x T hxT hT0 hIco hvan

/-- **3b-2a over the radius floor and the kernel identity** (`Thm1560KernelIdentityStatement`).
Conditional on 3b-2a-S-F and `Thm1560KernelIdentityStatement`. -/
theorem weakBckwdsDevCaptureTubeForwardChart_of_survivalFloor
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hfl : WeakBckwdsDevCaptureTubeForwardChartSurvivalFloorStatement.{u} E) :
    WeakBckwdsDevCaptureTubeForwardChartStatement.{u} E :=
  weakBckwdsDevCaptureTubeForwardChart_of_survival
    (weakBckwdsDevCaptureTubeForwardChartSurvival_of_floor hK hfl)

end RicciFlow.Bamler.Structure
