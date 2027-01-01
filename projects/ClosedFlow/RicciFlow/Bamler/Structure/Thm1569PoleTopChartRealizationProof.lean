/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PoleTopRegularStarProof
import RicciFlow.Bamler.Structure.NashFloorRow
import RicciFlow.Bamler.Structure.LimitRowWindowPStarDistance

/-! # Chart realization within the closed-top correspondence `C'`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_tdrrm` (l.5304) with
`Lem_conv_P_star` (l.4476) and `Prop_NN_variation_bound`, within the closed-top window
correspondence `C'` of `Thm1569PoleTopChartRealizationStatement`
(`Thm1569PoleTopRegularStarProof.lean`, child 2 of `thm1569PoleTopRegularStar_of_children`).

## Route

The closed-top window rows are restriction-branch support rows with pole time `0`
(`limitRowTopWindowNashSupportRow'`), and `C'` satisfies `Setting` at `J = {0}`. This is the
general-setting argument of `rowRadiusFloorSmooth'_of_children` (`NashSupportRowPrimeSmooth.lean`)
with its last step (`isSmoothAt_of_eventually_chart_bounds`) removed:

* the uniform Nash floor `nashSupportRowUniformNashFloor` (proved for every `Setting`) replaces
  the P-star bound of the window route;
* a positive `liminf` of the original radii gives a real floor `c`, and the original radius at
  `T + t` is at most the slab radius at `t` (`LimitRow.curvatureRadius_le_pstarSolution`), which
  is the row radius;
* the charts are `NashSupportRow'.exists_rowRegularChart`.

* `thm1569PoleTopChartRealization`: `Thm1569PoleTopChartRealizationStatement E`, no children.
* `thm1569PoleTopRegularStar_of_radiusTransfer`: `Thm1569PoleTopRegularStarStatement E` over
  child 1 (`Thm1569PoleTopRadiusTransferStatement`) alone.
* `thm1569PoleNashConvergence_of_radiusTransfer_singularNull`: the pole Nash convergence over
  child 1 and the singular-slice nullity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 2 of `thm1569PoleTopRegularStar_of_children`, proved** (`Lem_tdrrm` within `C'`).
A real `c` below the positive `liminf` of the original radii is an eventual floor for the row
radii of the closed-top window rows; the uniform Nash floor of the general `Setting` and the row
charts give, at one scale `r` with `n r < c`, `r² ≤ δ` and `[t - r², t + r²] ⊂ (s₁, 0)`, charts
with the bounds of Definition 9.20. -/
theorem thm1569PoleTopChartRealization : Thm1569PoleTopChartRealizationStatement.{u} E := by
  intro _ Y Z _hlim φ R C _hZ _hW a ha M _hM C' hS W hneg hconv hpos
  set ρ := limitRowTopWindowNashSupportRow' Z φ R M a with hρ
  obtain ⟨δ, hδ, B, hB⟩ := nashSupportRowUniformNashFloor (limitRowTopWindow Z φ R M a) C' {0}
    hS 1 Y one_pos ρ ⟨0, fun _ => le_rfl⟩ W hconv
  obtain ⟨c, -, hc0, hclt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hpos
  have hc : 0 < c := ENNReal.ofReal_pos.1 hc0
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal c ≤ (ρ k).radius (W (some k)) := by
    filter_upwards [eventually_lt_of_lt_liminf hclt] with k hk
    have h2 := hk.le.trans ((Z (φ (k + M))).curvatureRadius_le_pstarSolution
      (W (some k)).point.val ((W (some k)).time : ℝ))
    exact h2
  have hs : (0 : ℝ) ∈ Iic (0 : ℝ) ∩ Ioc a 0 := ⟨show (0 : ℝ) ≤ 0 from le_rfl, ha, le_rfl⟩
  have htI : ((W none).time : ℝ) ∈ Iic (0 : ℝ) ∩ Ioc a 0 :=
    (limitRowTopWindow Z φ R M a none).subset (W none).time.2
  obtain ⟨s₁, hs₁, hs₁t⟩ := hS.leftOpen none _ htI
  have hIcc : Icc s₁ 0 ⊆ Iic (0 : ℝ) ∩ Ioc a 0 := (hS.ordConnected none).out hs₁ hs
  have hrows : ∀ᶠ k in atTop, Icc s₁ 0 ⊆
      Icc (Z (φ (k + M))).shiftStart 0 ∩ Ioc a 0 :=
    (hS.converges s₁ 0 hIcc).2.1.mono fun _ hk => hk.1
  set t : ℝ := ((W none).time : ℝ) with ht
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast NeZero.pos (Module.finrank ℝ E)
  set m : ℝ := min δ (min ((t - s₁) / 2) ((0 - t) / 2)) with hm
  have hmpos : 0 < m := lt_min hδ (lt_min (by linarith) (by linarith))
  set r : ℝ := min (min 1 m) (c / (2 * Module.finrank ℝ E)) with hr_def
  have hr : 0 < r := lt_min (lt_min one_pos hmpos) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrm : r ≤ m := (min_le_left _ _).trans (min_le_right _ _)
  have hrc : r ≤ c / (2 * Module.finrank ℝ E) := min_le_right _ _
  have hr2 : r ^ 2 ≤ m := by nlinarith
  have hr2δ : r ^ 2 ≤ δ := hr2.trans (min_le_left _ _)
  have hr2l : r ^ 2 ≤ (t - s₁) / 2 := hr2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr2r : r ^ 2 ≤ (0 - t) / 2 := hr2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnr : (Module.finrank ℝ E : ℝ) * r < c := by
    have h1 : (Module.finrank ℝ E : ℝ) * r ≤ (Module.finrank ℝ E : ℝ) *
        (c / (2 * Module.finrank ℝ E)) := mul_le_mul_of_nonneg_left hrc hn.le
    have h2 : (Module.finrank ℝ E : ℝ) * (c / (2 * Module.finrank ℝ E)) = c / 2 := by
      field_simp
    linarith
  have htime : Tendsto (fun k => ((W (some k)).time : ℝ)) atTop (𝓝 t) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hα : 0 < noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-B) *
      (r / 2) ^ Module.finrank ℝ E := by
    have := noncollapseVolumeConstant_pos (Module.finrank ℝ E)
    positivity
  refine ⟨r, _, hr, hα, ?_⟩
  filter_upwards [hev, hrows, hB r hr hr2δ,
    htime.eventually (eventually_gt_nhds (by linarith : s₁ + r ^ 2 < t)),
    htime.eventually (eventually_lt_nhds (by linarith : t < 0 - r ^ 2))]
    with k hk hkI hkN hk₁ hk₂
  have hcurv : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * r) < (ρ k).radius (W (some k)) :=
    ((ENNReal.ofReal_lt_ofReal_iff hc).2 hnr).trans_le hk
  exact (ρ k).exists_rowRegularChart (W (some k)) r B s₁ 0 hr (hs₁t.trans hneg)
    (hkI.trans (hS.fullyDefined (some k))) hcurv
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) hkN

/-- **`Cor_RRstar_RR` within `C'` over the radius transfer alone** (child 1). -/
theorem thm1569PoleTopRegularStar_of_radiusTransfer
    (htr : Thm1569PoleTopRadiusTransferStatement.{u} E) :
    Thm1569PoleTopRegularStarStatement.{u} E :=
  thm1569PoleTopRegularStar_of_children E htr (thm1569PoleTopChartRealization E)

/-- **The pole Nash convergence of Theorem 15.69 over the radius transfer and the singular-slice
nullity.** -/
theorem thm1569PoleNashConvergence_of_radiusTransfer_singularNull
    (htr : Thm1569PoleTopRadiusTransferStatement.{u} E)
    (hsing : Thm1569PoleTopSingularNullStatement.{u} E) :
    Thm1569PoleNashConvergenceStatement.{u} E :=
  thm1569PoleNashConvergence_of_singularNull E htr (thm1569PoleTopChartRealization E) hsing

end RicciFlow.Bamler.Structure
