/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnFamilyTendstoProof
import RicciFlow.Bamler.Structure.LimitRowWindowChartRealizationOnProof
import RicciFlow.Bamler.Structure.Thm1528WindowNeighbourhoodProof

/-! # (Fam-Nb) the neighbourhood claim on a window of a limit over `(-S, 0]`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4848–4859, citing
Bamler II `SYNConvParabNbhd` (journal Theorem 9.24, `thm924`), in the setting l.4471–4480 with
`I_∞ = (-S, 0]`.

* `limitRowWindowParabolicNeighborhoodOn_at` — (Nb-0) `Lem_conv_P_star` on a window with the
  P-star depth `T_m = -a` explicit (the proof of `limitRowWindowParabolicNeighborhoodOn`).
* `limitRowOn_window_rows_thm924` — (Nb-1a) the row hypotheses of `thm924` at a scale `ρ/2`
  fixed in advance, `ρ² ≤ min 1 ((S + a)/2)` (port of `selbr_window_rows_thm924`): the waiting
  time Nash budget at `δ = min 1 ((S + a)/2)` needs only `S < εᵢ⁻¹`.
* `limitRowOn_window_neighbourhood_core` — (Nb-1b) the neighbourhood claim on one window with a
  real threshold (port of `selbr_window_neighbourhood_core`).

## Headlines

* `limitRowSlabLimitOnWindowNeighbourhood` — (Fam-Nb)
  `LimitRowSlabLimitOnWindowNeighbourhoodStatement`, proved.
* `limitRowSlabLimitOnFamilyExtension_of_spatialModulus` — (Fam) over (Fam-Sp) alone.

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*`, `Lem_tdrrm`(g), SC / FX or `Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Topology DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Geometry
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two positive errors fit under a strict gap (a copy of the private
`exists_error_budget_lt_on`). -/
private theorem exists_error_budget_lt_on_at {A₀ A₁ : ℝ≥0} (hA : A₀ < A₁) :
    ∃ e : ℝ≥0, 0 < e ∧ (A₀ : ℝ≥0∞) + ((e : ℝ≥0∞) + e) < A₁ := by
  have hA' : (A₀ : ℝ≥0∞) < A₁ := by exact_mod_cast hA
  obtain ⟨c, hc, hAc⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hA'
  obtain ⟨d, hd, hAd⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hAc
  refine ⟨min c d, lt_min hc hd, ?_⟩
  calc
    _ ≤ (A₀ : ℝ≥0∞) + ((c : ℝ≥0∞) + d) := add_le_add le_rfl
      (add_le_add (by exact_mod_cast min_le_left c d)
        (by exact_mod_cast min_le_right c d))
    _ = ((A₀ : ℝ≥0∞) + c) + d := (add_assoc _ _ _).symm
    _ < (A₁ : ℝ≥0∞) := hAd

/-- **(Nb-0) `Lem_conv_P_star` on a window with `T_m = -a`** (the sibling of
`limitRowWindowParabolicNeighborhoodOn` with the P-star depth explicit; its proof verbatim).
Points converging within the window correspondence lie, for large `k`, in one P-star
neighbourhood `P*(p, T; A, a, 0)` of the pole of the original rows. -/
theorem limitRowWindowParabolicNeighborhoodOn_at [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : ℕ → LimitRow.{0} E Y) (S : ℝ) (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
    (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn X φ R o).flow)
      (Ioc (-S) 0))
    (hX : IsLimitRowSlabLimitOn X φ (Ioc (-S) 0) R C) (a : ℝ) (M : ℕ) (hSa : -S < a)
    (ha : a < 0)
    (hS : Setting (limitRowWindowOn X φ R M a) (limitRowWindowCorrespondenceOn X φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (Z : ∀ o, (limitRowWindowOn X φ R M a o).flow.SpaceTime)
    (hconv : (limitRowWindowCorrespondenceOn X φ R C M a).PointConvergesWithin
      (fun o => (Z o).time) (fun o => (Z o).point) (∅ ∩ Ioo a 0)) :
    ∃ A : ℝ≥0, ∀ᶠ k in atTop,
      ∀ (hT : (X (φ (k + M))).T ∈ (X (φ (k + M))).D.carrier)
        (ht : (X (φ (k + M))).T + (Z (some k)).time ∈ (X (φ (k + M))).D.carrier)
        (hb : (X (φ (k + M))).T - ((⟨-a, neg_nonneg.mpr ha.le⟩ : ℝ≥0) : ℝ) ∈
          (X (φ (k + M))).D.carrier),
        (⟨⟨_, ht⟩, limitRowWindowRowPointOn X φ R M a k (Z (some k))⟩ :
          (metricFlowOfRicciFlowOn (X (φ (k + M))).interval (X (φ (k + M))).flow
            (X (φ (k + M))).kernel).SpaceTime) ∈
          (metricFlowOfRicciFlowOn (X (φ (k + M))).interval (X (φ (k + M))).flow
            (X (φ (k + M))).kernel).parabolicNeighborhood
            ⟨⟨_, hT⟩, (X (φ (k + M))).p⟩ A ⟨-a, neg_nonneg.mpr ha.le⟩ 0 hb := by
  have hta : a < ((Z none).time : ℝ) := (Z none).time.2.1.2.1
  have ht0 : ((Z none).time : ℝ) < 0 := (Z none).time.2.1.2.2
  set τ : ℝ := ((Z none).time : ℝ) with hτ
  have hRt : R.times = Ioc (-S) 0 := hX.2.1
  have hH : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hX.2.2.2.1 (Ioc (-S) 0) subset_rfl).concentrated
  let a₁ : ℝ := a + (τ - a) / 3
  let b₁ : ℝ := a + 2 * (τ - a) / 3
  have haa₁ : a < a₁ := by simp only [a₁]; linarith
  have hab₁ : a₁ < b₁ := by simp only [a₁, b₁]; linarith
  have hb₁τ : b₁ < τ := by simp only [b₁]; linarith
  have hR0 : ∀ s ∈ R.times, s ≤ 0 := fun s hs => (R.subset hs).2
  have hb₁R : b₁ ∈ R.times := by
    rw [hRt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨A₀, hA₀⟩ := MetricFlowPair.exists_wassersteinOnePrimal_conjugate_kernel_lt_of_nonpos
    R hR0 hX.2.2.2.2.1 hH ⟨τ, (Z none).time.2.2⟩ (Z none).point hb₁R hb₁τ
  obtain ⟨e, he, hbudget⟩ := exists_error_budget_lt_on_at (lt_add_one A₀)
  refine ⟨A₀ + 1, ?_⟩
  by_contra hbad
  rw [not_eventually] at hbad
  have hwin : Icc a₁ b₁ ⊆ (limitRowWindowOn X φ R M a none).times ∩ Iio τ := by
    intro u hu
    have hu0 : u ≤ 0 := by linarith [hu.2]
    have huS : -S < u := by linarith [hu.1]
    refine ⟨⟨⟨⟨huS, hu0⟩, by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩,
      (show u < τ by linarith [hu.2])⟩
    change u ∈ R.times
    rw [hRt]
    exact ⟨huS, hu0⟩
  have hxc := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).mp hconv).2 a₁ b₁
    hwin
  have hyc := hS.converges.conjugateFlowConvergesWithinOnCompacts a₁ b₁
    (fun u hu => (hwin hu).1)
  obtain ⟨ns, hns, hBn⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨κ, hκ, Nx, hNx, hxstrict⟩ := hxc.exists_subsequence_ae_strict hns
  obtain ⟨ψ, hψ, Ny, hNy, hystrict⟩ := hyc.exists_subsequence_ae_strict (hns.comp hκ)
  obtain ⟨s, hs, hsbad⟩ := exists_mem_Ioo_notMem_of_volume_eq_zero
    (measure_union_null hNx hNy) hab₁
  have hsc : s ∈ Icc a₁ b₁ := Ioo_subset_Icc_self hs
  have hsA : s ∈ (Ioc (-S) 0 ∩ Ioo a 0) ∩ Icc a₁ b₁ := ⟨(hwin hsc).1.1, hsc⟩
  obtain ⟨hxmem, hxW⟩ := hxstrict s ⟨⟨hwin hsc, hsA⟩, fun h => hsbad (Or.inl h)⟩
  obtain ⟨hymem, hyW⟩ := hystrict s ⟨⟨(hwin hsc).1, hsA⟩, fun h => hsbad (Or.inr h)⟩
  have hepos : (0 : ℝ≥0∞) < e := by exact_mod_cast he
  obtain ⟨k, ⟨hxk, hyk⟩, hxek, hyek⟩ := (((hψ.tendsto_atTop.eventually hxmem).and hymem).and
    ((hψ.tendsto_atTop.eventually (hxW e hepos)).and (hyW e hepos))).exists
  apply hBn (κ (ψ k))
  intro hT ht hb
  set m := ns (κ (ψ k)) with hm
  set W := X (φ (m + M)) with hW
  have hsm : s < ((Z (some m)).time : ℝ) := hxk.1.2
  have htm0 : ((Z (some m)).time : ℝ) < 0 := (Z (some m)).time.2.1.2.2
  have hsS : s ∈ Icc W.shiftStart 0 := hxk.1.1.2
  have htmS : ((Z (some m)).time : ℝ) ∈ Icc W.shiftStart 0 := (Z (some m)).time.2.2
  have hsτ : s < τ := hsc.2.trans_lt hb₁τ
  have hlow : W.T - ((⟨-a, neg_nonneg.mpr ha.le⟩ : ℝ≥0) : ℝ) ≤ W.T + s := by
    simp only
    linarith [hs.1]
  have hTs : W.T + s ∈ W.D.carrier := W.interval.out hb hT ⟨hlow, by linarith⟩
  let O := metricFlowOfRicciFlowOn W.interval W.flow W.kernel
  have h₁ : (⟨_, hb⟩ : W.D.carrier) ≤ ⟨_, hTs⟩ := hlow
  have h₂ : (⟨_, hTs⟩ : W.D.carrier) ≤ ⟨_, hT⟩ := show W.T + s ≤ W.T by linarith
  have h₃ : (⟨_, hTs⟩ : W.D.carrier) ≤ ⟨_, ht⟩ :=
    show W.T + s ≤ W.T + ((Z (some m)).time : ℝ) by linarith
  refine ⟨h₁.trans h₃, by simp only [NNReal.coe_zero, add_zero]; linarith, ?_⟩
  refine (O.wassersteinOnePrimal_kernel_mono_of_terminal_times ⟨_, hb⟩ ⟨_, hTs⟩ ⟨_, hT⟩ ⟨_, ht⟩
    h₁ h₂ h₃ W.p _).trans_lt ?_
  refine (W.original_wassersteinOnePrimal_le_slab hsS htmS hsm.le (Z (some m)).point hTs ht hT
    h₂ h₃).trans_lt ?_
  have hsR : s ∈ R.times := (hwin hsc).1.2
  have hsτ' : (⟨s, hsR⟩ : R.times) ≤ ⟨τ, (Z none).time.2.2⟩ := hsτ.le
  have hl := hA₀ s hsR hsc.2 hsτ'
  have he₁ := hyek hyk.1 (hwin hsc).1 hyk.2
  have he₂ := hxek hxk.1 (hwin hsc) hxk.2
  refine lt_of_le_of_lt ?_ hbudget
  exact (MetricFlow.wassersteinOnePrimal_le_add_map_costs_slices
    (limitRowWindowOn X φ R M a (some m)).flow (limitRowWindowOn X φ R M a none).flow
    ⟨s, hyk.1⟩ ⟨s, (hwin hsc).1⟩ _ _ (R.conjugate.probability ⟨s, hsR⟩)
    (R.flow.kernelProbability ⟨s, hsR⟩ ⟨τ, (Z none).time.2.2⟩ hsτ' (Z none).point)
    (((limitRowWindowCorrespondenceOn X φ R C M a).restrictTime
      inter_subset_left).isometry_embedding (some m) ⟨s, hyk.2.1⟩)
    (((limitRowWindowCorrespondenceOn X φ R C M a).restrictTime
      inter_subset_left).isometry_embedding none ⟨s, hyk.2.2⟩)).trans
    (add_le_add hl.le (add_le_add he₁ he₂))

/-- **(Nb-1a) The row hypotheses of Theorem 9.24 at a scale fixed in advance, on a window of a
limit over `(-S, 0]`** (port of `selbr_window_rows_thm924`). Let a window family converge within
the window correspondence, with row radius `> e ≥ n ρ` eventually,
`ρ² ≤ min 1 ((S + a)/2)` and `[t(X_∞) - ρ², t(X_∞) + ρ²] ⊂ (a, 0)` strictly. (Nb-0) with
`T_m = -a` and the waiting-time Nash budget at `δ = min 1 ((S + a)/2)` (the waiting condition is
`S < εᵢ⁻¹`) give one entropy floor; the row chart `limitRowWindowRowChartOn` has the bounds of
Definition 9.20 at scale `ρ`, so for large `k` the parabolic neighbourhood
`P°(X_k; ρ/2, -(ρ/2)², (ρ/2)²)` is unscathed with `|Rm| ≤ (ρ/2)⁻²` and `|B(X_k, ρ/2)| ≥ α`. -/
theorem limitRowOn_window_rows_thm924 [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {S : ℝ} (hS : ∀ k, S < (Z k).tolerance⁻¹) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)} (hZ : IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C) {a : ℝ}
    (hSa : -S < a) (ha : a < 0) {M : ℕ}
    (hSet : Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hIn : ∀ o, (limitRowWindowOn Z φ R M a o).times.Nontrivial)
    (W : ∀ o, (limitRowWindowOn Z φ R M a o).flow.SpaceTime)
    (hconv : (limitRowWindowCorrespondenceOn Z φ R C M a).PointConvergesWithin
      (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0))
    {ρ e : ℝ} (hρ : 0 < ρ) (hρδ : ρ ^ 2 ≤ min 1 ((S + a) / 2))
    (hnρ : (Module.finrank ℝ E : ℝ) * ρ ≤ e)
    (hlo : a + ρ ^ 2 < ((W none).time : ℝ)) (hhi : ((W none).time : ℝ) < -ρ ^ 2)
    (hrad : ∀ᶠ k in atTop, ENNReal.ofReal e < curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPointOn Z φ R M a k (W (some k)))
      ((Z (φ (k + M))).T + (W (some k)).time)) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ k in atTop,
      ∃ h : W (some k) ∈ (limitRowWindowOn Z φ R M a (some k)).flow.regularPart,
      (regularSpacetime hSet.ordConnected_times hIn hSet.regularPartsCompatible' (some k)
        ).IsOpenUnscathed ⟨W (some k), h⟩ (ρ / 2) ((ρ / 2) ^ 2) ((ρ / 2) ^ 2) ∧
      (regularSpacetime hSet.ordConnected_times hIn hSet.regularPartsCompatible' (some k)
        ).RmBoundedOn ((regularSpacetime hSet.ordConnected_times hIn
          hSet.regularPartsCompatible' (some k)).openParabolicNbhd ⟨W (some k), h⟩ (ρ / 2)
            ((ρ / 2) ^ 2) ((ρ / 2) ^ 2)) ((ρ / 2) ^ 2)⁻¹ ∧
      ENNReal.ofReal α ≤ regularBallVolume hSet.ordConnected_times hIn
        hSet.regularPartsCompatible' (some k) (W (some k)) (ρ / 2) := by
  obtain ⟨A, hmem⟩ := limitRowWindowParabolicNeighborhoodOn_at Z S φ R C hZ a M hSa ha hSet W
    hconv
  set d : ℝ := min 1 ((S + a) / 2) with hd_def
  have hd : 0 < d := lt_min one_pos (by linarith)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : 2 * d ≤ S + a := by
    have := min_le_right (1 : ℝ) ((S + a) / 2)
    linarith
  let δ : ℝ≥0 := ⟨d, hd.le⟩
  have hδ : 0 < δ := NNReal.coe_pos.mp hd
  let Tm : ℝ≥0 := ⟨-a, neg_nonneg.mpr ha.le⟩
  have htime : Tendsto (fun k => ((W (some k)).time : ℝ)) atTop (𝓝 ((W none).time : ℝ)) :=
    hconv.1
  let B := waitingTransportNashBudget (Module.finrank ℝ E) Y (A / NNReal.sqrt δ) (Tm / δ)
  refine ⟨noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-B) *
    (ρ / 2) ^ Module.finrank ℝ E, by
      have := noncollapseVolumeConstant_pos (Module.finrank ℝ E)
      positivity, ?_⟩
  filter_upwards [hrad, hmem, htime.eventually (eventually_gt_nhds hlo),
    htime.eventually (eventually_lt_nhds hhi)]
    with k hck hmk hk₁ hk₂
  set X := Z (φ (k + M)) with hX
  have hinv : S < X.tolerance⁻¹ := hS (φ (k + M))
  have hss : X.shiftStart < a := by
    rw [LimitRow.shiftStart_eq_neg_inv]
    linarith
  have heq : splittingStart X.T X.tolerance 1 = X.shiftStart + X.T := by
    rw [LimitRow.shiftStart_eq]; ring
  have hT : X.T ∈ X.D.carrier := X.window ⟨X.start_lt.le, le_rfl⟩
  have ht : X.T + ((W (some k)).time : ℝ) ∈ X.D.carrier :=
    X.window ⟨by rw [heq]; linarith only [hss, hk₁, sq_nonneg ρ],
      by linarith only [hk₂, sq_nonneg ρ]⟩
  have hwait : splittingStart X.T X.tolerance 1 ≤ X.T - Tm - 2 * (δ : ℝ) := by
    rw [heq, LimitRow.shiftStart_eq_neg_inv]
    change -X.tolerance⁻¹ + X.T ≤ X.T - (-a) - 2 * d
    linarith
  have hN := pointedNashEntropy_ge_of_original_parabolicNeighborhood X.S X.interval
    X.regular X.flow X.kernel ⟨X.T, hT⟩ ⟨_, ht⟩ A Tm δ hδ X.window hwait
    (show (δ : ℝ) ≤ 1 from hd1) X.start_le_sub_one hρ hρδ X.p
    (limitRowWindowRowPointOn Z φ R M a k (W (some k))) (hmk hT ht _) X.entropy
  have hcurv : ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * ρ) < curvatureRadius
      (Z (φ (k + M))).S (limitRowWindowRowPointOn Z φ R M a k (W (some k)))
      ((Z (φ (k + M))).T + (W (some k)).time) :=
    (ENNReal.ofReal_le_ofReal hnρ).trans_lt hck
  obtain ⟨ψ, y, hty, he, hb, hw⟩ := limitRowWindowRowChartOn Z φ R M a k (W (some k)) ρ B hρ
    hcurv (fun s hs => ⟨by linarith only [hs.1, hk₁], by linarith only [hs.2, hk₂]⟩)
    (by linarith only [hss, hk₁]) hN
  have hcl := regularClauses_of_bounds hSet.ordConnected_times hIn
    hSet.regularPartsCompatible' ψ y hty hρ hb hw
  rw [he] at hcl
  unfold RegularUnscathed RegularCurvatureBound at hcl
  obtain ⟨hreg, ⟨_h₁, hU⟩, ⟨_h₂, hRm⟩, hvol⟩ := hcl
  exact ⟨hreg, hU.isOpenUnscathed, fun φ hφ p hp =>
    hRm φ hφ p (RicciFlowSpacetime.openParabolicNbhd_subset_parabolicNbhd _ _ _ _ _ hp), hvol⟩

/-- **(Nb-1b) The neighbourhood claim on one window of a limit over `(-S, 0]`** (port of
`selbr_window_neighbourhood_core`, l.4848–4859). With
`ρ = min(e/(2n), √(min 1 ((S + a)/2)), √((t - a)/4), √(-t/4))`, fixed before the family, take
`U` from `exists_nhds_worldline_sliceBall_univ` at `D = ρ/2` and time width
`min((ρ/2)², (t - a)/4, -t/4)`; then (Nb-1a), `thm924` and assertion (a) along the worldline of
`x`, as in the `Iic 0` proof. -/
theorem limitRowOn_window_neighbourhood_core [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {S : ℝ} (hS : ∀ k, S < (Z k).tolerance⁻¹) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)} (hZ : IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C) {a : ℝ}
    (hSa : -S < a) (ha : a < 0) {M : ℕ}
    (hlt : ∀ j, (Z (φ (j + M))).shiftStart < a)
    (hSet : Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (x : (limitRowWindowOn Z φ R M a none).flow.SpaceTime)
    (hxR : x ∈ (limitRowWindowOn Z φ R M a none).flow.regularPart) {e : ℝ} (hepos : 0 < e) :
    ∃ U ∈ 𝓝 x, ∀ X' : ∀ o, (limitRowWindowOn Z φ R M a o).flow.SpaceTime, X' none ∈ U →
      (limitRowWindowCorrespondenceOn Z φ R C M a).PointConvergesWithin
        (fun o => (X' o).time) (fun o => (X' o).point) (∅ ∩ Ioo a 0) →
      (∀ᶠ k in atTop, ENNReal.ofReal e < curvatureRadius (Z (φ (k + M))).S
        (limitRowWindowRowPointOn Z φ R M a k (X' (some k)))
        ((Z (φ (k + M))).T + (X' (some k)).time)) →
      x ∈ smoothSet (limitRowWindowCorrespondenceOn Z φ R C M a) (∅ ∩ Ioo a 0)
        hSet.ordConnected_times (limitRowWindowOn_nontrivial hSa ha hlt hSet)
        hSet.regularPartsCompatible' := by
  have hIn := limitRowWindowOn_nontrivial hSa ha hlt hSet
  have htw : (x.time : ℝ) ∈ Ioo a 0 := x.time.2.1.2
  set t : ℝ := (x.time : ℝ) with ht_def
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast NeZero.one_le
  have hc1 : 0 < (t - a) / 4 := by linarith [ht_def, htw.1]
  have hc2 : 0 < -t / 4 := by linarith [ht_def, htw.2]
  set d : ℝ := min 1 ((S + a) / 2) with hd_def
  have hd : 0 < d := lt_min one_pos (by linarith)
  set ρ : ℝ := min (e / (2 * Module.finrank ℝ E)) (min (Real.sqrt d) (min (Real.sqrt ((t - a) / 4))
    (Real.sqrt (-t / 4)))) with hρ_def
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (Real.sqrt_pos.2 hd)
    (lt_min (Real.sqrt_pos.2 hc1) (Real.sqrt_pos.2 hc2)))
  have hρ1 : ρ ≤ e / (2 * Module.finrank ℝ E) := min_le_left _ _
  have hρδ : ρ ^ 2 ≤ d := sq_le_of_le_sqrt' hρ.le hd.le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρa : ρ ^ 2 ≤ (t - a) / 4 := sq_le_of_le_sqrt' hρ.le hc1.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρt : ρ ^ 2 ≤ -t / 4 := sq_le_of_le_sqrt' hρ.le hc2.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hnρ : (Module.finrank ℝ E : ℝ) * ρ ≤ e := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Module.finrank ℝ E)).1 hρ1
    nlinarith [ht_def]
  set δ : ℝ := min ((ρ / 2) ^ 2) (min ((t - a) / 4) (-t / 4)) with hδ_def
  have hδ : 0 < δ := lt_min (by positivity) (lt_min hc1 hc2)
  have hδ2 : δ ≤ (ρ / 2) ^ 2 := min_le_left _ _
  have hδ3 : δ ≤ (t - a) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ -t / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hIx : (limitRowWindowOn Z φ R M a none).times ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioo.mem_nhds htw) fun s hs =>
      hSet.fullyDefined none ⟨⟨by linarith [hs.1], hs.2.le⟩, hs⟩
  have hev := exists_nhds_worldline_sliceBall_univ (limitRowWindowOn Z φ R M a none).flow
    (hSet.ordConnected_times none) (hIn none) (hSet.regularPartsCompatible' none) hxR hIx
    (half_pos hρ) hδ
  refine ⟨_, hev, fun X' hq hconv hrad => ?_⟩
  obtain ⟨hqt, hqR, γ, hγw, hγx, hγq⟩ := hq
  set q := X' none with hq_def
  have hqt' := abs_lt.mp hqt
  have hlo : a + ρ ^ 2 < ((X' none).time : ℝ) := by
    change a + ρ ^ 2 < (q.time : ℝ)
    linarith [ht_def]
  have hhi : ((X' none).time : ℝ) < -ρ ^ 2 := by
    change (q.time : ℝ) < -ρ ^ 2
    linarith [ht_def]
  obtain ⟨α, hα, hP⟩ := limitRowOn_window_rows_thm924 hS hZ hSa ha hSet hIn X' hconv hρ hρδ hnρ
    hlo hhi hrad
  have hext : extend (P := limitRowWindowOn Z φ R M a) (X' none) (fun k => X' (some k)) = X' := by
    funext o
    cases o <;> rfl
  have hconv' : (limitRowWindowCorrespondenceOn Z φ R C M a).PointConvergesWithin
      (fun o => (extend (P := limitRowWindowOn Z φ R M a) (X' none) (fun k => X' (some k))
        o).time)
      (fun o => (extend (P := limitRowWindowOn Z φ R M a) (X' none) (fun k => X' (some k))
        o).point) (∅ ∩ Ioo a 0) := by
    rw [hext]
    exact hconv
  obtain ⟨-, h', Tstar, hT, hsub, -, -, hab⟩ := thm924 hSet hSet.ordConnected_times hIn
    hSet.regularPartsCompatible' (X' none) (fun k => X' (some k)) hconv'
    (limitRowWindowOn_htop (X' none))
    (ρ / 2) ((ρ / 2) ^ 2) ((ρ / 2) ^ 2) (((ρ / 2) ^ 2)⁻¹) α (half_pos hρ) (by positivity)
    (by positivity) hα hP
  set 𝓢 := regularSpacetime hSet.ordConnected_times hIn hSet.regularPartsCompatible' none
    with h𝓢
  have hτ : 𝓢.time (γ q.time) = q.time := hγq.1
  -- `t(x) < t(q) + T*`, by assertion (a) at the worldline point `y = x(t(q))`
  have key : (x.time : ℝ) < q.time + Tstar := by
    rcases le_or_gt (x.time : ℝ) q.time with h | h
    · linarith [ht_def, hT.1]
    by_contra hcon
    push Not at hcon
    have hlt' : Tstar < (ρ / 2) ^ 2 := by linarith [ht_def]
    have hg : ∃ s ∈ Ioc (-S) 0 ∩ Ioo a 0, ((X' none).time : ℝ) + Tstar < s :=
      ⟨t / 2, ⟨⟨by linarith [ht_def, htw.1], by linarith [ht_def, htw.2]⟩,
        by linarith [ht_def, htw.1], by linarith [ht_def, htw.2]⟩,
        by change (q.time : ℝ) + Tstar < t / 2; linarith [ht_def, htw.2]⟩
    have hy : γ q.time ∈ 𝓢.openParabolicNbhd ⟨X' none, h'⟩ (ρ / 2) ((ρ / 2) ^ 2) Tstar := by
      refine ⟨𝓢.sliceBall_subset_parabolicNbhd (by positivity) hT.1.le hγq, ?_⟩
      change 𝓢.time (γ q.time) ∈ Ioo ((q.time : ℝ) - (ρ / 2) ^ 2) (q.time + Tstar)
      rw [hτ]
      exact ⟨by linarith [ht_def, sq_nonneg (ρ / 2)], by linarith [ht_def, hT.1]⟩
    refine (hab hlt' hg).1 _ hy ⟨γ (q.time + Tstar), γ, ?_, ?_, rfl⟩
    · rw [hτ]
      refine hγw.mono (uIcc_subset_uIcc right_mem_uIcc ?_)
      rw [mem_uIcc]
      exact Or.inr ⟨by linarith [ht_def, hT.1], by linarith [ht_def]⟩
    · rw [hτ]
  -- `x ∈ P°(q; ρ/2, -(ρ/2)², T*) ⊆ ℛ*`
  refine hsub ⟨⟨x, hxR⟩, ⟨?_, ?_⟩, rfl⟩
  · rw [RicciFlowSpacetime.mem_parabolicNbhd]
    refine ⟨γ q.time, hγq, x.time, ⟨?_, key.le⟩, γ, ?_, ?_, hγx⟩
    · change (q.time : ℝ) - (ρ / 2) ^ 2 ≤ x.time
      linarith [ht_def]
    · rw [hτ, uIcc_comm]
      exact hγw
    · rw [hτ]
  · change (x.time : ℝ) ∈ Ioo ((q.time : ℝ) - (ρ / 2) ^ 2) (q.time + Tstar)
    exact ⟨by linarith [ht_def], key⟩

/-- **(Fam-Nb) `LimitRowSlabLimitOnWindowNeighbourhoodStatement E`** (l.4848–4859, on windows of a
limit over `(-S, 0]`): (Nb-1b) along `φ ∘ κ` at a real threshold below `ε`. -/
theorem limitRowSlabLimitOnWindowNeighbourhood :
    LimitRowSlabLimitOnWindowNeighbourhoodStatement E := by
  intro _ Y Z S hS φ R C hZ κ hκ a hSa ha hlt hSet x hx ε hε
  obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨U, hU, hUb⟩ := limitRowOn_window_neighbourhood_core hS
    (isLimitRowSlabLimitOn_subseq hZ hκ) hSa ha hlt hSet x hx (ENNReal.ofReal_pos.mp he)
  exact ⟨U, hU, fun X' hX' hc' hrad => hUb X' hX' hc' (hrad.mono fun k hk => heε.trans hk)⟩

/-- **(Fam) over (Fam-Sp) alone**: `limitRowSlabLimitOnFamilyExtension_of_children` with (Fam-Nb)
proved. -/
theorem limitRowSlabLimitOnFamilyExtension_of_spatialModulus
    (hsp : LimitRowSlabLimitOnWindowSpatialModulusStatement E) :
    LimitRowSlabLimitOnFamilyExtensionStatement E :=
  limitRowSlabLimitOnFamilyExtension_of_children hsp limitRowSlabLimitOnWindowNeighbourhood

end RicciFlow.Bamler.Structure
