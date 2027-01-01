/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusSuperlevelProof
import RicciFlow.Bamler.Structure.Lem1516gProof
import RicciFlow.Bamler.Structure.NashSupportRowPrimeConsumers
import RicciFlow.Bamler.MetricFlow.RegularParabolicTimeRestriction

/-! # Theorem 9.24 at the sharp radius `r < r̃(x)`, over the row-geometry child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (g), l.4830–4844,
citing Bamler II `SYNConvParabNbhd` (journal Theorem 9.24, `thm924`).

## Why `selbr_window_rows_thm924` stops at `ρ/2`

The cap is in the row-side input, not in Theorem 9.24. The rows are read through one
regular chart with the bounds of Definition 9.20 at scale `ρ`, which the chart theorem
gives only under `r_Rm > n ρ`; `regularClauses_of_bounds` then turns them into the
clauses at `ρ/2`, because the slice ball of radius `ρ/2` is the only one known to lie in
the chart ball of radius `ρ`. Every window row is a closed Ricci flow read as a
`NashSupportRow'` (`limitRowWindowNashSupportRow'`). Its slice distance is the Riemannian
distance, its points survive, and `r_Rm > r` bounds `|Rm|` by `r⁻²` on the whole box
`B(x, r) × [t - r², t + r²]`. So the row-side hypotheses hold at the full radius `r`. This
is the repository's child `Lem1516gRowGeometryStatement`, which is stated for any setting
with `NashSupportRow'` rows. Only the row-side input is missing. Theorem 9.24, the window
selection and the transfer to `R` are all proved.

## Proof of `Thm1560SlabRadiusFiniteUnscathedStatement`

Take the window `(a, 0)`, `a = t(x) - r² - 1`, of a far tail of `φ ∘ ψ`. Take a window
family converging to `x`; its slab radii tend to `r̃(x) > r` (`Thm1560IsSlabWindowRadius`),
so `lem1516g_finite` applies at every height `T⁺ < m = min(r², -t(x))`. If every such height
gives an unscathed window neighbourhood, so does `m` (`lem1516g_isOpenUnscathed_of_lt`), and
the death clause is vacuous at `T = m`. Otherwise some height `T⁺` returns `T' < T⁺`, and the
death clause holds at `T'`. The window contains the times `(t(x) - r², t(x) + T)`, so both
properties pass to `ℛ` of `R.flow` (`isExtendedOpenUnscathed_restrictRegularPart_iff`,
`extendedOpenParabolicNbhd_restrictRegularPart_image_of_window`,
`survivalTimes_restrictRegularPart`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Transfer from an open time restriction -/

section Transfer

variable {I J : Set ℝ} {F : MetricFlow.{u} I}
  (hJI : J ⊆ I) (hJ : J.OrdConnected) (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
  (hleft : ∀ t : J, IsLeftAccumulationTime J t)
  (hI : I.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
  (hc : ∀ c d : F.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart)
  (hcJ : ∀ c d : (F.restrict hJI).RegularChart,
    c.toRegularPartChart.Compatible d.toRegularPartChart)

/-- The window hypothesis of the restriction lemmas, at the finite radius `r`. -/
theorem sharp924_window_ofReal (x : (F.restrict hJI).regularPart) {r T : ℝ} (hr : 0 < r)
    (hwin : ∀ t ∈ I, (x.1.time : ℝ) - r ^ 2 < t → t < (x.1.time : ℝ) + T → t ∈ J) :
    ∀ t ∈ I, ENNReal.ofReal ((x.1.time : ℝ) - t) < ENNReal.ofReal r ^ (2 : ℕ) →
      t < (x.1.time : ℝ) + T → t ∈ J := by
  intro t ht hm hp
  rw [← ENNReal.ofReal_pow hr.le] at hm
  have hm' := (ENNReal.ofReal_lt_ofReal_iff (pow_pos hr 2)).mp hm
  exact hwin t ht (by linarith) hp

/-- **Unscathedness passes from an open time restriction to the flow** when the restriction
retains every time of `(t(x) - r², t(x) + T)`. -/
theorem sharp924_isOpenUnscathed_of_restrict (x : (F.restrict hJI).regularPart) {r T : ℝ}
    (hr : 0 < r)
    (hwin : ∀ t ∈ I, (x.1.time : ℝ) - r ^ 2 < t → t < (x.1.time : ℝ) + T → t ∈ J)
    (h : ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).IsOpenUnscathed x r (r ^ 2) T) :
    (F.regularPartSpacetime hI hIn hc).IsOpenUnscathed
      ((restrictRegularPartHomeomorph hJI hJ hopen hleft) x).val r (r ^ 2) T := by
  have h1 := (((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).isExtendedOpenUnscathed_ofReal_iff
    x hr T).mpr h
  have h2 := (isExtendedOpenUnscathed_restrictRegularPart_iff hJI hJ hopen hleft hI hIn hJn hc
    hcJ x (ENNReal.ofReal r) T
    (sharp924_window_ofReal hJI x hr hwin)).mp h1
  exact ((F.regularPartSpacetime hI hIn hc).isExtendedOpenUnscathed_ofReal_iff _ hr T).mp h2

/-- **The death clause passes from an open time restriction to the flow** when the restriction
retains every time of `(t(x) - r², t(x) + T)` and the time `t(x) + T`. -/
theorem sharp924_death_of_restrict (x : (F.restrict hJI).regularPart) {r T : ℝ} (hr : 0 < r)
    (hwin : ∀ t ∈ I, (x.1.time : ℝ) - r ^ 2 < t → t < (x.1.time : ℝ) + T → t ∈ J)
    (hTJ : (x.1.time : ℝ) + T ∈ J)
    (h : ∀ z ∈ ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).openParabolicNbhd x r
        (r ^ 2) T,
      (x.1.time : ℝ) + T ∉ ((F.restrict hJI).regularPartSpacetime hJ hJn hcJ).survivalTimes z) :
    ∀ z ∈ (F.regularPartSpacetime hI hIn hc).openParabolicNbhd
        ((restrictRegularPartHomeomorph hJI hJ hopen hleft) x).val r (r ^ 2) T,
      (x.1.time : ℝ) + T ∉ (F.regularPartSpacetime hI hIn hc).survivalTimes z := by
  intro z hz hsurv
  let SJ := (F.restrict hJI).regularPartSpacetime hJ hJn hcJ
  let S := F.regularPartSpacetime hI hIn hc
  rw [← S.extendedOpenParabolicNbhd_ofReal _ hr T] at hz
  rw [← extendedOpenParabolicNbhd_restrictRegularPart_image_of_window hJI hJ hopen hleft hI hIn
    hJn hc hcJ x (ENNReal.ofReal r) T
    (sharp924_window_ofReal hJI x hr hwin)] at hz
  obtain ⟨zJ, hzJ, rfl⟩ := hz
  rw [SJ.extendedOpenParabolicNbhd_ofReal x hr T] at hzJ
  refine h zJ hzJ ?_
  rw [survivalTimes_restrictRegularPart hJI hJ hopen hleft hI hIn hJn hc hcJ zJ]
  exact ⟨hsurv, hTJ⟩

end Transfer

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The finite-radius statement -/

/-- **`Thm1560SlabRadiusFiniteUnscathedStatement` over the row-geometry child** (Bamler III,
proof of `Lem_tdrrm` (g), l.4830–4844; Bamler II Theorem 9.24 at the sharp radius `r < r̃(x)`).
`lem1516g_finite` on the window `(t(x) - r² - 1, 0)` of a far tail of `φ ∘ ψ`, for the window
rows `limitRowWindowNashSupportRow'`. The heights below `m = min(r², -t(x))` give either an
unscathed neighbourhood at `m`, with a vacuous death clause, or a death at some `T' < m`.
Both pass to `ℛ` of `R.flow`. -/
theorem thm1560SlabRadiusFiniteUnscathed_of_rowGeometry
    (hgeo : ∀ [NeZero (Module.finrank ℝ E)], Lem1516gRowGeometryStatement.{u} E) :
    Thm1560SlabRadiusFiniteUnscathedStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x hx r hr hrL
  set S := thm1560Spacetime R.flow hI hIn hcompat with hS_def
  set t : ℝ := S.time x with ht_def
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set a : ℝ := t - r ^ 2 - 1 with ha_def
  have ha0 : a < 0 := by linarith
  have hZ' := isLimitRowSlabLimit_subseq hZ hRad.1
  obtain ⟨N, hNs⟩ := hZ'.exists_setting_restrict hlim a
  obtain ⟨hlt, hSw⟩ := hNs N le_rfl
  have hInw := limitRowWindow_nontrivial ha0 hlt hSw
  have hsw : t ∈ Ioo a 0 := ⟨by linarith, hx⟩
  -- the window as an open time restriction of `R.flow`
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hJmem : ∀ s : ℝ, a < s → s < 0 → s ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    fun s h1 h2 => ⟨⟨h2.le, h1, h2⟩, hmem s h2.le⟩
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    exact isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(a + t) / 2, hJmem _ (by linarith) (by linarith)⟩,
        show (a + t) / 2 < (t : ℝ) by linarith⟩
  have hcJ := hSw.regularPartsCompatible' none
  -- the point `x` in the window, and a window family converging to it
  let xw := limitRowWindowPoint Z (φ ∘ ψ) R N a (x : R.flow.SpaceTime).time.2 hsw
    (x : R.flow.SpaceTime).point
  have hxw : xw ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart :=
    limitRowWindowPoint_mem_regularPart Z (φ ∘ ψ) R hZ'.2.1 N a _ hsw _ x.2
  obtain ⟨X, hX0, hXc, -⟩ := hSw.converges.exists_pointConvergesWithin_of_full_times
    (hSw.ordConnected none) (fun n => hSw.fullyDefined (some n))
    (fun n => (hInw (some n)).nonempty) hSw.hConcentrated xw
  have hxX : X none ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart := hX0 ▸ hxw
  have hXt : ((X none).time : ℝ) = t := by rw [hX0]; rfl
  have hT := hRad.2 x.val a N hlt hSw X (by rw [hX0]; rfl) hXc
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal r <
      (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a k).radius (X (some k)) :=
    hT.eventually (eventually_gt_nhds hrL)
  let SJ := (R.flow.restrict (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ⊆ R.times)).regularPartSpacetime hJ (hInw none) hcJ
  let xr : (R.flow.restrict (inter_subset_right :
    (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ⊆ R.times)).regularPart := ⟨X none, hxX⟩
  let e := restrictRegularPartHomeomorph (F := R.flow) inter_subset_right hJ hopen hleft
  have hex : (e xr).val = x := by
    apply Subtype.ext
    rw [restrictRegularPartHomeomorph_apply]
    change (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = x.val
    rw [hX0]
    rfl
  have hxrt : ((xr.1.time : ℝ)) = t := hXt
  -- the finite-radius outputs on the window
  have hfin := fun {Tp : ℝ} (hTp : 0 < Tp) (hTpr : Tp ≤ r ^ 2)
      (hs : ∃ s ∈ Iic (0 : ℝ) ∩ Ioo a 0, ((X none).time : ℝ) + Tp < s) =>
    lem1516g_finite hgeo hSw hInw one_pos (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a)
      ⟨0, fun _ => le_rfl⟩ X hXc hxX hr hTp hTpr hs hev
  set m : ℝ := min (r ^ 2) (-t) with hm_def
  have hm : 0 < m := lt_min hr2 (by linarith)
  have hmr : m ≤ r ^ 2 := min_le_left _ _
  have hmt : m ≤ -t := min_le_right _ _
  have hwin : ∀ T : ℝ, T ≤ m → ∀ s ∈ R.times, (xr.1.time : ℝ) - r ^ 2 < s →
      s < (xr.1.time : ℝ) + T → s ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times := by
    intro T hTm s _ h1 h2
    rw [hxrt] at h1 h2
    exact hJmem s (by linarith) (by linarith)
  by_cases hall : ∀ Tp, 0 < Tp → Tp < m → SJ.IsOpenUnscathed xr r (r ^ 2) Tp
  · have hU := lem1516g_isOpenUnscathed_of_lt SJ xr hm hall
    have hU' := sharp924_isOpenUnscathed_of_restrict inter_subset_right hJ hopen hleft hI hIn
      (hInw none) hcompat hcJ xr hr (hwin m le_rfl) hU
    rw [hex] at hU'
    refine ⟨m, hm, hmr, hU', fun hlt' hneg => ?_⟩
    exfalso
    rcases min_choice (r ^ 2) (-t) with h | h
    · rw [← hm_def] at h
      linarith
    · rw [← hm_def] at h
      change t + m < 0 at hneg
      linarith
  · push Not at hall
    obtain ⟨Tp, hTp, hTpm, hnot⟩ := hall
    obtain ⟨T', hT', -, hU, hd⟩ := hfin hTp (hTpm.le.trans hmr)
      ⟨(t + Tp) / 2, (hJmem _ (by linarith) (by linarith)).1, by rw [hXt]; linarith⟩
    have hT'lt : T' < Tp := by
      rcases hT'.2.lt_or_eq with h | h
      · exact h
      · exact absurd (h ▸ hU) hnot
    obtain ⟨hdie, -⟩ := hd hT'lt
      ⟨(t + T') / 2, (hJmem _ (by linarith [hT'.1]) (by linarith)).1, by
        rw [hXt]; linarith⟩
    have hU' := sharp924_isOpenUnscathed_of_restrict inter_subset_right hJ hopen hleft hI hIn
      (hInw none) hcompat hcJ xr hr (hwin T' (by linarith)) hU
    have hdie' := sharp924_death_of_restrict inter_subset_right hJ hopen hleft hI hIn
      (hInw none) hcompat hcJ xr hr (hwin T' (by linarith))
      (by rw [hxrt]; exact hJmem _ (by linarith [hT'.1]) (by linarith)) hdie
    rw [hex] at hU' hdie'
    refine ⟨T', hT'.1, by linarith, hU', fun _ _ => ?_⟩
    rw [hxrt] at hdie'
    exact hdie'

/-! ## Headlines -/

/-- **`Thm1560SlabRadiusUnscathedStatement`** (`Lem_tdrrm` (g)) over the row-geometry child. -/
theorem thm1560SlabRadiusUnscathed_of_rowGeometry
    (hgeo : ∀ [NeZero (Module.finrank ℝ E)], Lem1516gRowGeometryStatement.{u} E) :
    Thm1560SlabRadiusUnscathedStatement.{u} E :=
  thm1560SlabRadiusUnscathed_of_finite (thm1560SlabRadiusFiniteUnscathed_of_rowGeometry hgeo)

end RicciFlow.Bamler.Structure
