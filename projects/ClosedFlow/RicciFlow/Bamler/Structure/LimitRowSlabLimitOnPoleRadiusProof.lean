/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnSelectionSplit
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnPoleSublevelCoverProof
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnRadiusSingularProof

/-! # Child (W3b) `LimitRowSlabLimitOnPoleRadius`: the pole-truncated radius on a window limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16(a) (`Lem_tdrrm`(a),
l.4741–4748) for the rows truncated at their poles (`I_i = (-T_i, 0]`, l.4475), and the
comparison `r̃ = 0 ⇒ r̃^tr = 0` of the proof of Theorem 15.28(a) (l.4991–4995), in the setting
l.4471–4480 with `I_∞ = (-S, 0]`.

## Proved here

* `limitRowSlabLimitOn_radius_zero_poleTrunc` — the window port of the proved
  `thm1528_radius_zero_poleTrunc`: a window value of the truncated rows along a subsequence `ψ`
  (with the reindexed `C`) vanishes on `𝒮* = {r̃ = 0}`. No padding is needed here: the family
  of `φ` converging to `z` restricted to the indices `ψ (k + M) - M` is a family of `φ ∘ ψ`.
* `limitRowSlabLimitOnPoleRadius_of_children` — (W3b) over (W2a) and (W2b), applied to the
  truncated rows (`poleTrunc` keeps the slab pair, so `C` is a correspondence of their family);
  the subsequence correspondence is `C` reindexed (`limitRowSubseqCorrespondenceOn`), which is
  what makes the zero transfer true.
* `limitRowSlabLimitOnPoleRadius_of_compare_family` — (W3b) over (Cmp) and (Fam).
* `limitRowSlabLimitOnCover_of_originalData_compare_family` — (W3) over (W3a-D), (Cmp), (Fam).
* `limitRowSlabLimitOnStarCover_of_originalData_compare_family` — (W) over (W3a-D), (Cmp),
  (Fam) (W2 being (Cmp) + (Fam), W1 and W4 proved).

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*`, `Lem_tdrrm`(g), `BoxesTwoSixteenEighteenSweep`,
`NashRowStarCoverGlue`, `Box216BridgeTransport` or `Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The zero transfer -/

/-- **`r̃ = 0 ⇒ r̃^tr = 0` on a window limit** (window port of `thm1528_radius_zero_poleTrunc`).
`rad` is a radius of the rows `Z` along `φ` on the window `(a, 0)` of tail `M`; `v` is a window
value at `z` of the truncated rows along `φ ∘ ψ` with `C` reindexed. Restrict a window family of
`φ` converging to `z` to the indices `σ k = ψ (k + M) - M`: it is a window family of `φ ∘ ψ`, so
its truncated radii tend to `v`, and its row radii tend to `rad z = 0`; with
`ρ² = min (-t, t - a) / 2`, `min (r^tr, ρ) ≤ r` (`poleTrunc_min_curvatureRadius_le`,
`shiftStart < a`), so `v = 0`. -/
theorem limitRowSlabLimitOn_radius_zero_poleTrunc [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {S : ℝ} (hS : ∀ k, S < (Z k).tolerance⁻¹) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)} (hZ : IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C) {a : ℝ} {M : ℕ}
    (ha : -S < a)
    (hSet : Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {rad : R.flow.SpaceTime → ℝ≥0∞} (hrad : IsThm1528RadiusOn Z φ R C M a rad)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {z : R.flow.SpaceTime} {v : ℝ≥0∞}
    (hv : LimitRowWindowConvOn (fun i => (Z i).poleTrunc) φ S R C ψ z v)
    (hz : z ∈ thm1528Star rad a) : v = 0 := by
  obtain ⟨hsw, h0⟩ := hz
  have hlt := (limitRowSlabLimitOnSetting Z S hS φ R C hZ a ha.le M).1
  -- a window family of `φ` converging to `z`
  have hne : ∀ k, ((limitRowWindowOn Z φ R M a (some k)).times).Nonempty :=
    fun k => ⟨z.time, hSet.fullyDefined (some k)
      ⟨⟨((hlt k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  obtain ⟨W, hW, hconv, -⟩ := hSet.converges.exists_pointConvergesWithin_of_full_times
    (hSet.ordConnected none) (fun k => hSet.fullyDefined (some k)) hne hSet.hConcentrated
    (limitRowWindowPointOn Z φ R M a z.time.2 hsw z.point)
  -- the indices `σ k = ψ (k + M) - M`
  let σ : ℕ → ℕ := fun k => ψ (k + M) - M
  have hσM : ∀ k, σ k + M = ψ (k + M) := fun k => by
    have h1 : k + M ≤ ψ (k + M) := hψ.id_le (k + M)
    change ψ (k + M) - M + M = ψ (k + M)
    omega
  have hσ : StrictMono σ := fun i j hij => by
    have := hψ (show i + M < j + M by omega)
    have := hσM i
    have := hσM j
    omega
  -- the truncated rows along `φ ∘ ψ`
  have hZt : IsLimitRowSlabLimitOn (fun i => (Z i).poleTrunc) φ (Ioc (-S) 0) R C := hZ
  have hSt : ∀ k, S < ((fun i => (Z i).poleTrunc) k).tolerance⁻¹ := hS
  obtain ⟨hlt', hSet'⟩ := limitRowSlabLimitOnSetting (E := E) (fun i => (Z i).poleTrunc) S hSt
    (φ ∘ ψ) R _ (isLimitRowSlabLimitOn_subseq hZt hψ) a ha.le M
  let Q : ℕ → Type := fun i =>
    (((Z i).slabPair).restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime
  let X' : ∀ o, (limitRowWindowOn (fun i => (Z i).poleTrunc) (φ ∘ ψ) R M a o).flow.SpaceTime :=
    fun o => match o with
    | none => W none
    | some k => cast (congrArg (fun j => Q (φ j)) (hσM k)) (W (some (σ k)))
  have hX' : HEq X' (fun o : Option ℕ => W (o.map σ)) := by
    refine Function.hfunext rfl fun o o' ho => ?_
    obtain rfl := eq_of_heq ho
    cases o with
    | none => rfl
    | some k => exact cast_heq _ _
  have hg : (fun o => Option.map ψ (Option.map (· + M) o)) =
      fun o => Option.map (· + M) (Option.map σ o) := by
    funext o
    cases o with
    | none => rfl
    | some k => exact congrArg some (hσM k).symm
  have h3 := limitRowOn_window_transport_symm (W := Ioo a 0) (J := ∅ ∩ Ioo a 0)
    (X := fun o : Option ℕ => W (o.map σ)) C (Option.map ψ) (Option.map (· + M))
    (fun o => Option.map (· + M) (Option.map σ o)) hg
    (limitRowSubseqOn_domains_eq (fun i => (Z i).poleTrunc) φ ψ _)
    (limitRowSubseqOn_family_heq (fun i => (Z i).poleTrunc) φ ψ R)
    (limitRowSubseqCorrespondenceOn_heq (fun i => (Z i).poleTrunc) φ R C ψ) hX'
    (hconv.comp_strictMono hσ)
  have hX'0 : X' none = limitRowWindowPointOn (fun i => (Z i).poleTrunc) (φ ∘ ψ) R M a
      z.time.2 hsw z.point := hW
  -- the truncated radii tend to `v`
  have hg' : Tendsto (fun k => curvatureRadius (Z (φ (ψ (k + M)))).poleTrunc.S
      (X' (some k)).point.val ((Z (φ (ψ (k + M)))).T + ((X' (some k)).time : ℝ))) atTop
      (𝓝 v) := hv a M ha hSet' hsw X' hX'0 h3
  -- the row radii tend to `rad z = 0`
  have hcast : ∀ (j j' : ℕ) (e : j' = j) (x : Q (φ j')),
      curvatureRadius (Z (φ j)).S (cast (congrArg (fun j => Q (φ j)) e) x).point.val
          ((Z (φ j)).T + ((cast (congrArg (fun j => Q (φ j)) e) x).time : ℝ)) =
        curvatureRadius (Z (φ j')).S x.point.val ((Z (φ j')).T + (x.time : ℝ)) := by
    rintro j j' rfl x
    rfl
  have hf : Tendsto (fun k => curvatureRadius (Z (φ (ψ (k + M)))).S
      (X' (some k)).point.val ((Z (φ (ψ (k + M)))).T + ((X' (some k)).time : ℝ))) atTop
      (𝓝 (rad z)) :=
    ((hrad z hsw W hW hconv).comp hσ.tendsto_atTop).congr fun k =>
      (hcast _ _ (hσM k) (W (some (σ k)))).symm
  -- the cap `ρ`
  set t0 : ℝ := (z.time : ℝ) with ht0
  set δ : ℝ := min (-t0) (t0 - a) / 2 with hδdef
  have hδ : 0 < δ := half_pos (lt_min (by linarith [hsw.2]) (by linarith [hsw.1]))
  have hδ1 : δ ≤ -t0 / 2 := by
    rw [hδdef]
    linarith [min_le_left (-t0) (t0 - a)]
  have hδ2 : δ ≤ (t0 - a) / 2 := by
    rw [hδdef]
    linarith [min_le_right (-t0) (t0 - a)]
  set ρ : ℝ := Real.sqrt δ with hρdef
  have hρ2 : ρ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hδ
  have htt : Tendsto (fun k => ((X' (some k)).time : ℝ)) atTop (𝓝 t0) := by
    have h : Tendsto (fun k => ((X' (some k)).time : ℝ)) atTop (𝓝 ((X' none).time : ℝ)) :=
      h3.1
    have he : (((X' none).time : ℝ)) = t0 := by rw [hX'0]; rfl
    rwa [he] at h
  have hev : ∀ᶠ k in atTop, t0 - δ < ((X' (some k)).time : ℝ) ∧
      ((X' (some k)).time : ℝ) < t0 + δ :=
    htt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hmin : ∀ᶠ k in atTop,
      min (curvatureRadius (Z (φ (ψ (k + M)))).poleTrunc.S (X' (some k)).point.val
        ((Z (φ (ψ (k + M)))).T + ((X' (some k)).time : ℝ))) (ENNReal.ofReal ρ) ≤
      curvatureRadius (Z (φ (ψ (k + M)))).S (X' (some k)).point.val
        ((Z (φ (ψ (k + M)))).T + ((X' (some k)).time : ℝ)) := by
    filter_upwards [hev] with k hk
    have hs := hlt' k
    have hse := (Z (φ (ψ (k + M)))).shiftStart_eq
    change (Z (φ (ψ (k + M)))).shiftStart < a at hs
    refine (Z (φ (ψ (k + M)))).poleTrunc_min_curvatureRadius_le ?_ ?_
    · rw [hρ2]
      linarith [hk.2]
    · rw [hρ2]
      linarith [hk.1]
  have hlim0 : min v (ENNReal.ofReal ρ) ≤ rad z :=
    le_of_tendsto_of_tendsto (hg'.min tendsto_const_nhds) hf hmin
  rw [h0] at hlim0
  rcases min_le_iff.mp hlim0 with h | h
  · exact nonpos_iff_eq_zero.mp h
  · exact absurd (ENNReal.ofReal_pos.mpr hρ) (not_lt.mpr h)

/-! ## (W3b) over the selection children -/

/-- **(W3b) over (W2a) and (W2b)** for the truncated rows. `poleTrunc` keeps the slab pair and
the tolerance, so `(φ, R, C)` is a window limit of the truncated rows; the diagonal
(`exists_subseq_limitRowWindowConvOn`) gives `ψ` and `r̃^tr` with the window clause along `ψ`
for `C` reindexed (`limitRowSubseqCorrespondenceOn`), which is `IsThm1528RadiusOn` on every
window and vanishes on `𝒮*` (`limitRowSlabLimitOn_radius_zero_poleTrunc`). -/
theorem limitRowSlabLimitOnPoleRadius_of_children
    (hsel : LimitRowSlabLimitOnPointSelectionStatement E)
    (hext : LimitRowSlabLimitOnExtensionStatement E) :
    LimitRowSlabLimitOnPoleRadiusStatement E := by
  intro _ Y Z S hS φ R C hZ a M ha hSet rad hrad
  have hZt : IsLimitRowSlabLimitOn (fun i => (Z i).poleTrunc) φ (Ioc (-S) 0) R C := hZ
  have hSt : ∀ k, S < ((fun i => (Z i).poleTrunc) k).tolerance⁻¹ := hS
  obtain ⟨ψ, hψ, rad', hrad'⟩ := exists_subseq_limitRowWindowConvOn hSt hZt
    (hsel _ S hSt φ R C hZt) (hext _ S hSt φ R C hZt)
  exact ⟨ψ, hψ, limitRowSubseqCorrespondenceOn _ φ R C ψ, isLimitRowSlabLimitOn_subseq hZt hψ,
    rad', fun a' M' ha' hSet' z hsw W hW hconv => hrad' z a' M' ha' hSet' hsw W hW hconv,
    fun z hz => limitRowSlabLimitOn_radius_zero_poleTrunc hS hZ ha hSet hrad hψ (hrad' z) hz⟩

/-- **(W3b) over (Cmp) and (Fam)**, the children of (W2). -/
theorem limitRowSlabLimitOnPoleRadius_of_compare_family
    (hcmp : LimitRowSlabLimitOnCompareStatement E)
    (hfam : LimitRowSlabLimitOnFamilyExtensionStatement E) :
    LimitRowSlabLimitOnPoleRadiusStatement E :=
  limitRowSlabLimitOnPoleRadius_of_children (limitRowSlabLimitOnPointSelection_of_compare hcmp)
    (limitRowSlabLimitOnExtension_of_children hcmp hfam)

/-! ## (W3) and (W) -/

/-- **(W3) over (W3a-D), (Cmp) and (Fam)**: (W3a) is (W3a-D)
(`limitRowSlabLimitOnPoleSublevelCover_of_originalData`), (W3b) is (Cmp) + (Fam). -/
theorem limitRowSlabLimitOnCover_of_originalData_compare_family (n : ℕ)
    (hdata : LimitRowSlabLimitOnPoleOriginalDataStatement E)
    (hcmp : LimitRowSlabLimitOnCompareStatement E)
    (hfam : LimitRowSlabLimitOnFamilyExtensionStatement E) :
    LimitRowSlabLimitOnCoverStatement E n :=
  limitRowSlabLimitOnCover_of_children n
    (limitRowSlabLimitOnPoleSublevelCover_of_originalData n 4 hdata)
    (limitRowSlabLimitOnPoleRadius_of_compare_family hcmp hfam)

/-- **(W) over (W3a-D), (Cmp) and (Fam)**: (W2) is (Cmp) + (Fam)
(`limitRowSlabLimitOnRadiusSelection_of_compare_family`), (W3) as above, (W1) and (W4) proved
(`limitRowSlabLimitOnStarCover_of_selection_cover`). -/
theorem limitRowSlabLimitOnStarCover_of_originalData_compare_family
    (hdata : ∀ n : ℕ, LimitRowSlabLimitOnPoleOriginalDataStatement (EuclideanSpace ℝ (Fin n)))
    (hcmp : ∀ n : ℕ, LimitRowSlabLimitOnCompareStatement (EuclideanSpace ℝ (Fin n)))
    (hfam : ∀ n : ℕ, LimitRowSlabLimitOnFamilyExtensionStatement (EuclideanSpace ℝ (Fin n))) :
    LimitRowSlabLimitOnStarCoverStatement :=
  limitRowSlabLimitOnStarCover_of_selection_cover
    (fun n => limitRowSlabLimitOnRadiusSelection_of_compare_family (hcmp n) (hfam n))
    (fun n => limitRowSlabLimitOnCover_of_originalData_compare_family n (hdata n) (hcmp n)
      (hfam n))

end RicciFlow.Bamler.Structure
