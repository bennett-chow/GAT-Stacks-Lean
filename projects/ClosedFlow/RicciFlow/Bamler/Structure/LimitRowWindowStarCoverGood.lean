/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWindowStarCoverGoodPiece

/-! # The space-time cover of `𝒮*` on the windows of a good sequence, general rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_SS_dimension_bound_limit`
(a) at `Δ = 1` (Theorem 15.28(a)) with Lemma 15.16(a) (`Lem_tdrrm`(a)), in the setting of
Subsection `subsec_setup_limit` (`I_i = (-T_i, 0]`), for rows that need not end at their pole.

The window data only see the rows at times `≤ T_i`, so the rows truncated at their poles
(`truncRows`, `LimitRowWindowStarCoverGoodPiece.lean`) have the same family, windows and
correspondences. Only the curvature radius changes: its two-sided time window is cut at `T_i`.

* `LimitRow.isGreatest_truncate`: the truncated rows end at their poles.
* `LimitRow.truncate_min_curvatureRadius_le`: at `T + s`, `ρ² ≤ -s`, the truncated radius cut
  at `ρ` is at most the row radius.
* `truncRows_radius_zero`: a radius of a subsequence of the truncated rows vanishes wherever a
  window radius of the original rows vanishes.
* `limitRowWindowStarSpaceTimeCoverGood` (**proved**):
  `LimitRowWindowStarSpaceTimeCoverGoodStatement`, from `thm1528StarCoverPoleOne` on a
  subsequence of the truncated rows (`thm1528RadiusSelection`) and
  `limitRowWindowStarRadiusZero` on the original rows.

No `ℛ ⊆ ℛ*`, Nash-transfer, null or star-cover statement for all sequences is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRow

variable {Y : ℝ}

/-- The truncated row ends at its pole. -/
theorem isGreatest_truncate (Z : LimitRow.{u} E Y) :
    IsGreatest Z.truncate.D.carrier Z.truncate.T :=
  show IsGreatest (Z.D.carrier ∩ Iic Z.T) Z.T from
    ⟨⟨Z.window ⟨Z.start_lt.le, le_rfl⟩, mem_Iic.2 le_rfl⟩, fun _ ht => mem_Iic.1 ht.2⟩

/-- **The truncated radius is the row radius below the pole.** At `T + s` with `ρ² ≤ -s`, the
truncated curvature radius cut at `ρ` is at most the curvature radius of the row. -/
theorem truncate_min_curvatureRadius_le (Z : LimitRow.{u} E Y) (x : Z.M) {s ρ : ℝ}
    (hρ : ρ ^ 2 ≤ -s) :
    min (curvatureRadius Z.truncate.S x (Z.T + s)) (ENNReal.ofReal ρ) ≤
      curvatureRadius Z.S x (Z.T + s) := by
  unfold curvatureRadius
  apply thm1528Pole_min_parabolicBoundRadius_le
  intro s' hs' hst
  have h2 := (abs_le.mp hst).2
  exact ⟨hs', show s' ≤ Z.T by linarith⟩

end LimitRow

/-- The truncated rows are a limit-row slab limit with the same data. -/
theorem isLimitRowSlabLimit_truncRows [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) :
    IsLimitRowSlabLimit (truncRows Z) φ R C :=
  hZ

/-- A sequence tends to `0` if it is eventually below a sequence tending to `0` once cut at a
fixed positive level. -/
theorem tendsto_zero_of_min_le {f g : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0))
    (hc : 0 < c) (h : ∀ᶠ k in atTop, min (g k) c ≤ f k) : Tendsto g atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [(tendsto_order.1 hf).2 (min ε c) (lt_min hε hc), h] with k hk hm
  have h1 : min (g k) c < min ε c := hm.trans_lt hk
  have h2 : g k < c :=
    (min_lt_iff.mp (h1.trans_le (min_le_right _ _))).resolve_right (lt_irrefl _)
  rw [min_eq_left h2.le] at h1
  exact (h1.trans_le (min_le_left _ _)).le

/-- **The zero set of the radius survives truncation.** Let `rad` be a window radius of the
original rows and `rad'` a radius of a subsequence `φ ∘ ψ` of the truncated rows. Wherever `rad`
vanishes at a window time, so does `rad'`: a window sequence of the subsequence, padded by a
window sequence of the original sequence, converges within the original window (as in
`thm1528_radius_agree`), so the original radii along it tend to `0`; below the pole the
truncated radii cut at `√(-t/2)` are at most the original ones. -/
theorem truncRows_radius_zero [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {rad' : R.flow.SpaceTime → ℝ≥0∞}
    (hrad' : Thm1528IsFullRadius (truncRows Z) (φ ∘ ψ) R
      (thm1528SubseqCorrespondence (truncRows Z) φ R C ψ) rad')
    {a : ℝ} {M : ℕ} (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {rad : R.flow.SpaceTime → ℝ≥0∞} (hrad : IsThm1528Radius Z φ R C M a rad)
    (z : R.flow.SpaceTime) (hsw : (z.time : ℝ) ∈ Ioo a 0) (h0 : rad z = 0) : rad' z = 0 := by
  have hZt : IsLimitRowSlabLimit (truncRows Z) φ R C := hZ
  have hZ' := isLimitRowSlabLimit_subseq hZt hψ
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' a
  obtain ⟨M', hNM', hMM'⟩ : ∃ M', N ≤ M' ∧ M ≤ M' := ⟨max N M, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨hlt', hS'⟩ := hN M' hNM'
  have hne' : ∀ k, ((limitRowWindow (truncRows Z) (φ ∘ ψ) R M' a (some k)).times).Nonempty :=
    fun k => ⟨z.time, hS'.fullyDefined (some k)
      ⟨⟨((hlt' k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  have hne : ∀ k, ((limitRowWindow Z φ R M a (some k)).times).Nonempty :=
    fun k => ⟨z.time, hS.fullyDefined (some k) ⟨⟨((hlt k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  obtain ⟨W', hW', hconv', -⟩ := hS'.converges.exists_pointConvergesWithin_of_full_times
    (hS'.ordConnected none) (fun k => hS'.fullyDefined (some k)) hne' hS'.hConcentrated
    (limitRowWindowPoint (truncRows Z) (φ ∘ ψ) R M' a z.time.2 hsw z.point)
  obtain ⟨W, hW, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k)) hne hS.hConcentrated
    (limitRowWindowPoint Z φ R M a z.time.2 hsw z.point)
  -- the subsequence indices inside the original tail
  let σ : ℕ → ℕ := fun k => ψ (k + M') - M
  have hσM : ∀ k, σ k + M = ψ (k + M') := fun k => by
    have h1 : k + M' ≤ ψ (k + M') := hψ.id_le (k + M')
    change ψ (k + M') - M + M = ψ (k + M')
    omega
  have hσ : StrictMono σ := fun i j hij => by
    have := hψ (show i + M' < j + M' by omega)
    have := hσM i
    have := hσM j
    omega
  -- the type of a window point at row index `m`
  let Q : ℕ → Type u := fun m =>
    (((Z (φ m)).slabPair).restrict
      (inter_subset_left : Icc (Z (φ m)).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime
  let ys : ∀ k, (limitRowWindow Z φ R M a (some (σ k))).flow.SpaceTime := fun k =>
    cast (congrArg Q (hσM k).symm) (W' (some k))
  let Yf : ∀ o, (limitRowWindow Z φ R M a (Option.map σ o)).flow.SpaceTime := fun o =>
    match o with
    | none => W none
    | some k => ys k
  have hX : HEq W' Yf := by
    refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o with
    | none =>
      change HEq (W' none) (W none)
      rw [hW', hW]
      rfl
    | some k => exact (cast_heq _ _).symm
  have hg : (fun o => Option.map ψ (Option.map (· + M') o)) =
      fun o => Option.map (· + M) (Option.map σ o) := by
    funext o
    cases o with
    | none => rfl
    | some k => exact congrArg some (hσM k).symm
  have hconvY := thm1528_window_transport (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map ψ) (Option.map (· + M')) _ hg (thm1528_subseq_domains_eq Z φ ψ)
    (thm1528_subseq_family_heq Z φ ψ R) (thm1528SubseqCorrespondence_heq Z φ R C ψ) hX hconv'
  have hXW : (fun o : Option ℕ => match o with
      | none => W none
      | some n => W (some n)) = W := by
    funext o
    cases o <;> rfl
  have hconvX := (pointConvergesWithin_congr hXW (∅ ∩ Ioo a 0)).mpr hconv
  have hpad := pointConvergesWithin_padSubseq (limitRowWindowCorrespondence Z φ R C M a)
    (W none) (fun n => W (some n)) hσ ys hconvX hconvY
  have h1 := hrad z hsw (fun o => match o with
      | none => W none
      | some n => padSubseq ys (fun n => W (some n)) n) hW hpad
  rw [h0] at h1
  have h2 := hrad' a M' hlt' hS' z hsw W' hW' hconv'
  have hcast : ∀ (m m' : ℕ) (h : m' = m) (x : Q m'),
      curvatureRadius (Z (φ m)).S (cast (congrArg Q h) x).point.val
          ((Z (φ m)).T + ((cast (congrArg Q h) x).time : ℝ)) =
        curvatureRadius (Z (φ m')).S x.point.val ((Z (φ m')).T + (x.time : ℝ)) := by
    rintro m m' rfl x
    rfl
  have hf : Tendsto (fun k => curvatureRadius (Z (φ (ψ (k + M')))).S (W' (some k)).point.val
      ((Z (φ (ψ (k + M')))).T + ((W' (some k)).time : ℝ))) atTop (𝓝 0) := by
    refine (h1.comp hσ.tendsto_atTop).congr fun k => ?_
    simp only [Function.comp_apply, padSubseq_apply hσ]
    exact hcast _ _ (hσM k).symm (W' (some k))
  -- the window times converge to the time of `z`, which is negative
  have htime : Tendsto (fun k => ((W' (some k)).time : ℝ)) atTop (𝓝 (z.time : ℝ)) := by
    have h := ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv').1
    rw [hW'] at h
    exact h
  have hz0 : (z.time : ℝ) < 0 := hsw.2
  have hev : ∀ᶠ k in atTop, ((W' (some k)).time : ℝ) < (z.time : ℝ) / 2 :=
    (tendsto_order.1 htime).2 _ (by linarith)
  set ρ : ℝ := Real.sqrt (-(z.time : ℝ) / 2) with hρ
  have hρ2 : ρ ^ 2 = -(z.time : ℝ) / 2 := Real.sq_sqrt (by linarith)
  have hρ0 : 0 < ENNReal.ofReal ρ := ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hg0 := tendsto_zero_of_min_le hf hρ0 (hev.mono fun k hk =>
    LimitRow.truncate_min_curvatureRadius_le (Z (φ (ψ (k + M')))) (W' (some k)).point.val
      (by rw [hρ2]; linarith))
  exact tendsto_nhds_unique h2 hg0

/-- **The space-time cover of `𝒮*` on the windows of a good sequence, general rows**
(`LimitRowWindowStarSpaceTimeCoverGoodStatement`). The proof of
`limitRowWindowStarSpaceTimeCoverAt_of_pole`, with Theorem 15.28(a) at the pole
(`thm1528StarCoverPoleOne`) applied to a subsequence of the truncated rows (`truncRows`), which
end at their poles and have the same window data, with its radius `rad'`
(`thm1528RadiusSelection`); `𝒮*` lies in `{rad = 0}` (`limitRowWindowStarRadiusZero`, original
rows) and `{rad = 0} ⊆ {rad' = 0}` (`truncRows_radius_zero`). -/
theorem limitRowWindowStarSpaceTimeCoverGood :
    LimitRowWindowStarSpaceTimeCoverGoodStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hgood
  classical
  obtain ⟨rad, hrad⟩ := hgood
  intro a M hlt hS hIn
  -- a radius of a subsequence of the truncated rows, on a window of that subsequence
  have hZt : IsLimitRowSlabLimit (truncRows Z) φ R C := hZ
  obtain ⟨ψ, hψ, rad', hrad'⟩ := thm1528RadiusSelection Y (truncRows Z) hlim φ R C hZt
  have hZ' := isLimitRowSlabLimit_subseq hZt hψ
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' a
  obtain ⟨hlt', hS'⟩ := hN N le_rfl
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => by rw [hR]; exact hx
  have hconc : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated
  obtain ⟨t₁, ht₁⟩ := (hIn none).nonempty
  have ha : a < 0 := ht₁.1.2.1.trans ht₁.1.2.2
  let x₀ : R.flow.SpaceTime :=
    ⟨⟨0, hmem 0 le_rfl⟩, (R.nonempty_slice ⟨0, hmem 0 le_rfl⟩).some⟩
  let Tn : ℕ → ℝ≥0 := limitRowCoverTime a ha
  have hbase : ∀ i, (x₀.time : ℝ) - Tn i ∈ R.times := fun i =>
    hmem _ (by change (0 : ℝ) - _ ≤ 0; linarith [limitRowCoverTime_pos a ha i])
  let P2 : ℕ → ℕ → Set (limitRowWindow Z φ R M a none).flow.SpaceTime := fun i k =>
    {w | limitRowWindowToLimit w ∈
      R.flow.parabolicNeighborhood x₀ (k : ℝ≥0) (Tn i) 0 (hbase i)}
  refine ⟨fun j => P2 (Nat.unpair j).1 (Nat.unpair j).2, ?_, ?_⟩
  · intro w _
    have ht := w.time.2.1.2
    obtain ⟨j₁, hj₁⟩ := exists_limitRowCoverTime_le a ha ht.1
    have hle : (⟨(x₀.time : ℝ) - Tn j₁, hbase j₁⟩ : R.times) ≤
        (limitRowWindowToLimit w).time := by
      change (0 : ℝ) - _ ≤ (w.time : ℝ)
      linarith
    obtain ⟨y⟩ := R.nonempty_slice ⟨(x₀.time : ℝ) - Tn j₁, hbase j₁⟩
    have hfin : wassersteinOnePrimal
        (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tn j₁, hbase j₁⟩ x₀.time
          (show (x₀.time : ℝ) - Tn j₁ ≤ x₀.time from sub_le_self _ (Tn j₁).coe_nonneg)
          x₀.point)
        (R.flow.kernelProbability ⟨(x₀.time : ℝ) - Tn j₁, hbase j₁⟩
          (limitRowWindowToLimit w).time hle (limitRowWindowToLimit w).point) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (wassersteinOnePrimal_triangle _
        (Measure.dirac y).toProbabilityMeasure _)
      exact ENNReal.add_ne_top.2 ⟨R.flow.wassersteinOnePrimal_kernel_dirac_ne_top hconc _ _ _ _ _,
        R.flow.wassersteinOnePrimal_dirac_kernelProbability_ne_top hconc _ _ _ _ _⟩
    obtain ⟨j₂, hj₂⟩ := ENNReal.exists_nat_gt hfin
    refine mem_iUnion.2 ⟨Nat.pair j₁ j₂, ?_⟩
    simp only [Nat.unpair_pair]
    refine ⟨hle, ?_, ?_⟩
    · change (w.time : ℝ) ≤ 0 + ((0 : ℝ≥0) : ℝ)
      simp only [NNReal.coe_zero, add_zero]
      exact ht.2.le
    · simpa using hj₂
  · intro j
    suffices H : ∀ i k : ℕ, ∃ a' σ r₀ C₀ η : ℝ,
        a' ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ∧ 0 < σ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧
        η < ((1 : ℕ) : ℝ) ∧
        (∀ z ∈ P2 i k, a' + σ ≤ (z.time : ℝ)) ∧
        ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
          ∃ c : Finset (limitRowWindow Z φ R M a none).flow.SpaceTime,
            (c : Set (limitRowWindow Z φ R M a none).flow.SpaceTime) ⊆ P2 i k ∧
            (c.card : ℝ) ≤
              C₀ * (r : ℝ) ^ (-(Module.finrank ℝ E : ℝ) - 2 + ((1 : ℕ) : ℝ) - η) ∧
            ∀ z ∈ P2 i k, z ∈ {z | z ∉ smoothSet (limitRowWindowCorrespondence Z φ R C M a)
                (∅ ∩ Ioo a 0) hS.ordConnected_times hIn hS.regularPartsCompatible'} →
              ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈
                  (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times,
                z ∈ (limitRowWindow Z φ R M a none).flow.parabolicNeighborhood q r (r ^ 2)
                  (r ^ 2) hb from H _ _
    intro i k
    have hT0 := limitRowCoverTime_pos a ha i
    have hTa := limitRowCoverTime_lt a ha i
    obtain ⟨rbar, Cst, hrbar, hCst, hcov⟩ := thm1528StarCoverPoleOne (E := E)
      (n := Module.finrank ℝ E) rfl Y (k : ℝ≥0) (Tn i) (1 / 2) (by norm_num)
    have hσ : 0 < (-(Tn i : ℝ) - a) / 2 := by linarith
    refine ⟨(a - Tn i) / 2, (-(Tn i : ℝ) - a) / 2, min rbar (min ((-(Tn i : ℝ) - a) / 2) 1),
      Cst, 1 / 2, ⟨⟨?_, ?_, ?_⟩, hmem _ ?_⟩, hσ, lt_min hrbar (lt_min hσ one_pos), hCst,
      by norm_num, ?_, ?_⟩
    · change (a - Tn i) / 2 ≤ 0
      linarith
    · linarith
    · linarith
    · linarith
    · rintro z ⟨hy, -, -⟩
      have hy' : (0 : ℝ) - Tn i ≤ (z.time : ℝ) := hy
      linarith
    · intro r hr
      have hr' : (r : ℝ) ∈ Ioc (0 : ℝ) rbar := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
      have hrσ : (r : ℝ) ≤ (-(Tn i : ℝ) - a) / 2 :=
        hr.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hr1 : (r : ℝ) ≤ 1 := hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hr2 : ((r ^ 2 : ℝ≥0) : ℝ) ≤ (-(Tn i : ℝ) - a) / 2 := by
        push_cast
        nlinarith [hr.1]
      obtain ⟨c, hcsub, hcard, hcov'⟩ := hcov (truncRows Z)
        (fun j => (Z j).isGreatest_truncate) hlim (φ ∘ ψ) R _ hZ' a N hlt' hS' rad'
        (hrad' a N hlt' hS') hTa x₀ rfl (hbase i) r hr'
      let toW : c → (limitRowWindow Z φ R M a none).flow.SpaceTime := fun q =>
        limitRowWindowPoint Z φ R M a q.1.time.2 (hcsub q.2).1.1 q.1.point
      refine ⟨c.attach.image toW, ?_, ?_, ?_⟩
      · intro w hw
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hw
        exact (hcsub q.2).2
      · have h1 : ((c.attach.image toW).card : ℝ) ≤ c.card := by
          exact_mod_cast Finset.card_image_le.trans (Finset.card_attach).le
        exact h1.trans hcard
      · intro w hwU hwB
        have hsw : ((limitRowWindowToLimit w).time : ℝ) ∈ Ioo a 0 := w.time.2.1.2
        have h0 : rad (limitRowWindowToLimit w) = 0 :=
          limitRowWindowStarRadiusZero Y Z hlim φ R C hZ a M hlt hS hIn rad
            (hrad a M hlt hS) (limitRowWindowToLimit w) hsw hwB
        have h0' : rad' (limitRowWindowToLimit w) = 0 :=
          truncRows_radius_zero hlim hZ hψ hrad' hlt hS (hrad a M hlt hS) _ hsw h0
        obtain ⟨q, hq, hb, hwq⟩ := hcov' (limitRowWindowToLimit w) ⟨⟨hsw, h0'⟩, hwU⟩
        have hqa : (q.time : ℝ) ∈ Ioo a 0 := (hcsub hq).1.1
        obtain ⟨hqt, -, -⟩ := (hcsub hq).2
        have hqt' : (0 : ℝ) - Tn i ≤ (q.time : ℝ) := hqt
        refine ⟨toW ⟨q, hq⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
          ⟨⟨?_, ?_, ?_⟩, hb⟩, hwq⟩
        · change (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ 0
          linarith [hqa.2, (r ^ 2 : ℝ≥0).coe_nonneg]
        · change a < (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ)
          linarith
        · change (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) < 0
          linarith [hqa.2, (r ^ 2 : ℝ≥0).coe_nonneg]

end RicciFlow.Bamler.Structure
