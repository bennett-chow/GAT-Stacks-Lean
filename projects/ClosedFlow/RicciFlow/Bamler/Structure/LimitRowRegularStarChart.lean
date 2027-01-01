/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStar
import RicciFlow.Bamler.Structure.OriginalParabolicEntropy
import RicciFlow.Bamler.Volume.Noncollapse

/-! # Chart realization on limit-row windows from a positive curvature-radius `liminf`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5304 (`Lem_tdrrm`) and l.5277
(`Lem_conv_P_star`, `Prop_NN_variation_bound`). The limit-row form of
`BadRowWindowChart.lean`, with the same proof: a positive `liminf` of the curvature radii
at points converging within the window correspondence gives one scale `ρ` below the radius
`liminf` and the window margins; the P-star bound to the pole and the waiting-time Nash
budget (`pointedNashEntropy_ge_of_original_parabolicNeighborhood`) give one entropy floor at
that scale, hence one volume constant.

* `LimitRowWindowRowChartStatement E` (**child**): at one row point, a curvature radius
  above `n ρ`, a two-sided window margin and an entropy floor `-B` at scale `ρ²` give a
  regular chart of the window row with the bounds of Definition 9.20 at scale `ρ` and
  volume constant `c_n e^{-B} (ρ/2)^n`. The `ℝⁿ` form is
  `regularChartOfRicciFlowOn_bounds_of_entropy_curvatureRadius`; the model `E` needs the
  chart over `ℝ^{dim E}`.
* `LimitRowWindowParabolicNeighborhoodStatement E` (`Lem_conv_P_star`, proved in
  `LimitRowRegularStarParabolic.lean`): points converging within the window correspondence
  lie eventually in one P-star neighborhood of the pole of the original rows.
* `limitRowWindowChartRealization_of_children`: `LimitRowWindowChartRealizationStatement E`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The splitting window of a limit row reaches one unit below the pole. -/
theorem LimitRow.start_le_sub_one {Y : ℝ} (Z : LimitRow.{u} E Y) :
    splittingStart Z.T Z.tolerance 1 ≤ Z.T - 1 := by
  have h1 : 1 ≤ Z.tolerance⁻¹ := (one_le_inv₀ Z.tolerance_mem.1).mpr Z.tolerance_mem.2.le
  simp only [splittingStart, one_pow, mul_one]
  linarith

variable (E) in
/-- **Child (one row chart, Bamler II §9 introduction and Bamler I Theorem 6.1).** At a
point `z` of the `k`-th window row at time `t`, a curvature radius `> n ρ` at the
untranslated time `T + t`, the window margin `[t - ρ², t + ρ²] ⊆ (a, 0)`, the slab margin
`shiftStart < t - ρ²` and the Nash floor `-B ≤ 𝒩_{x}(ρ²)` give a regular chart of the
window row through `z` with the bounds of Definition 9.20 at scale `ρ` and volume
constant `c_n e^{-B} (ρ/2)^n`. True: the `ℝⁿ` case is
`regularChartOfRicciFlowOn_bounds_of_entropy_curvatureRadius` with the support chart
`ricciFlowHeatKernelSupportRegularChart` restricted to the open window; in the model `E`
the same chart is read in `ℝ^{dim E}` through a linear isometry `E ≃ ℝ^{dim E}`. The
limit-row form of `BadRowWindowRowChartStatement` (`badRowWindowRowChart_of_limitRow`). -/
def LimitRowWindowRowChartStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (M : ℕ) (a : ℝ) (k : ℕ)
    (z : (limitRowWindow Z φ R M a (some k)).flow.SpaceTime) (ρ B : ℝ), 0 < ρ →
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * ρ) < curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPoint Z φ R M a k z) ((Z (φ (k + M))).T + z.time) →
    Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ Ioo a 0 →
    (Z (φ (k + M))).shiftStart < z.time - ρ ^ 2 →
    -B ≤ pointedNashEntropy (Z (φ (k + M))).S.base.metric (Z (φ (k + M))).K
      ((Z (φ (k + M))).T + z.time - ρ ^ 2) ((Z (φ (k + M))).T + z.time)
      (limitRowWindowRowPoint Z φ R M a k z) →
    ∃ (ψ : (limitRowWindow Z φ R M a (some k)).flow.RegularChart) (y : ψ.Carrier)
      (ht : (z.time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (y, ⟨_, ht⟩) = z ∧
      (ψ.toChartFlow y z.time).Bounds ρ (noncollapseVolumeConstant (Module.finrank ℝ E) *
        Real.exp (-B) * (ρ / 2) ^ Module.finrank ℝ E) ∧
      Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ ψ.openTimes

variable (E) in
/-- **`Lem_conv_P_star`, Bamler III l.5277, on limit-row windows.** Points converging within
the window correspondence lie, for large `k`, in one P-star neighborhood `P*(p, T; A, -T_m, 0)`
of the pole of the original rows. Proved in `LimitRowRegularStarParabolic.lean`
(`limitRowWindowParabolicNeighborhood`). -/
def LimitRowWindowParabolicNeighborhoodStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime,
        (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
          (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0) →
        ∃ A Tm : ℝ≥0, ∀ᶠ k in atTop,
          ∀ (hT : (Z (φ (k + M))).T ∈ (Z (φ (k + M))).D.carrier)
            (ht : (Z (φ (k + M))).T + (W (some k)).time ∈ (Z (φ (k + M))).D.carrier)
            (hb : (Z (φ (k + M))).T - Tm ∈ (Z (φ (k + M))).D.carrier),
            (⟨⟨_, ht⟩, limitRowWindowRowPoint Z φ R M a k (W (some k))⟩ :
              (metricFlowOfRicciFlowOn (Z (φ (k + M))).interval (Z (φ (k + M))).flow
                (Z (φ (k + M))).kernel).SpaceTime) ∈
              (metricFlowOfRicciFlowOn (Z (φ (k + M))).interval (Z (φ (k + M))).flow
                (Z (φ (k + M))).kernel).parabolicNeighborhood
                ⟨⟨_, hT⟩, (Z (φ (k + M))).p⟩ A Tm 0 hb

/-- A positive `liminf` gives one scale below it and below the two window margins. -/
private theorem exists_scale_of_liminf_pos {f : ℕ → ℝ≥0∞}
    (hf : 0 < liminf f atTop) {n : ℕ} (hn : 0 < n)
    {a t T δ : ℝ} (hat : a < t) (htT : t < T) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 ≤ δ ∧ a < t - ρ ^ 2 ∧ t + ρ ^ 2 < T ∧
      ∀ᶠ k in atTop, ENNReal.ofReal ((n : ℝ) * ρ) < f k := by
  obtain ⟨c, _, hc, hcf⟩ := ENNReal.lt_iff_exists_real_btwn.mp hf
  have hcpos : 0 < c := ENNReal.ofReal_pos.mp hc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let ρ := min (c / (2 * n))
    (min (Real.sqrt δ / 2) (min (Real.sqrt (t - a) / 2) (Real.sqrt (T - t) / 2)))
  have hρ : 0 < ρ := lt_min (div_pos hcpos (by positivity))
    (lt_min (half_pos (Real.sqrt_pos.mpr hδ))
      (lt_min (half_pos (Real.sqrt_pos.mpr (sub_pos.mpr hat)))
        (half_pos (Real.sqrt_pos.mpr (sub_pos.mpr htT)))))
  have hρc : ρ ≤ c / (2 * n) := min_le_left _ _
  have hρδ : ρ ≤ Real.sqrt δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρa : ρ ≤ Real.sqrt (t - a) / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρT : ρ ≤ Real.sqrt (T - t) / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsδ : ρ ^ 2 < δ := by
    have hh : ρ < Real.sqrt δ := hρδ.trans_lt (half_lt_self (Real.sqrt_pos.mpr hδ))
    have h := (sq_lt_sq₀ hρ.le (Real.sqrt_nonneg δ)).mpr hh
    simpa only [Real.sq_sqrt hδ.le] using h
  have hsa : ρ ^ 2 < t - a := by
    have hh := hρa.trans_lt (half_lt_self (Real.sqrt_pos.mpr (sub_pos.mpr hat)))
    have h := (sq_lt_sq₀ hρ.le (Real.sqrt_nonneg (t - a))).mpr hh
    simpa only [Real.sq_sqrt (sub_nonneg.mpr hat.le)] using h
  have hsT : ρ ^ 2 < T - t := by
    have hh := hρT.trans_lt (half_lt_self (Real.sqrt_pos.mpr (sub_pos.mpr htT)))
    have h := (sq_lt_sq₀ hρ.le (Real.sqrt_nonneg (T - t))).mpr hh
    simpa only [Real.sq_sqrt (sub_nonneg.mpr htT.le)] using h
  refine ⟨ρ, hρ, hsδ.le, by linarith only [hsa], by linarith only [hsT], ?_⟩
  have hnc : (n : ℝ) * ρ < c := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 2 * n by positivity)).mp hρc
    nlinarith only [h, hcpos]
  exact (eventually_lt_of_lt_liminf hcf).mono fun k hk =>
    (ENNReal.ofReal_le_ofReal hnc.le).trans_lt hk

/-- **Chart realization on limit-row windows** (`LimitRowWindowChartRealizationStatement`),
closed over the row-chart and P-star children. -/
theorem limitRowWindowChartRealization_of_children
    (hchart : LimitRowWindowRowChartStatement.{u} E)
    (hnbhd : LimitRowWindowParabolicNeighborhoodStatement.{u} E) :
    LimitRowWindowChartRealizationStatement.{u} E := by
  intro _ Y X hlim φ R C hX a M hS Z hconv hcurv
  obtain ⟨A, Tm, hmem⟩ := hnbhd Y X hlim φ R C hX a M hS Z hconv
  have hta : a < ((Z none).time : ℝ) := (Z none).time.2.1.2.1
  have ht0 : ((Z none).time : ℝ) < 0 := (Z none).time.2.1.2.2
  obtain ⟨ρ, hρ, hsmall, hlo, hhi, hcurv'⟩ := exists_scale_of_liminf_pos hcurv
    (NeZero.pos (Module.finrank ℝ E)) hta ht0 (one_pos : (0 : ℝ) < 1)
  have htime : Tendsto (fun k => ((Z (some k)).time : ℝ)) atTop (𝓝 ((Z none).time : ℝ)) :=
    hconv.1
  have hstart : Tendsto (fun k => (X (φ (k + M))).shiftStart) atTop atBot :=
    (LimitRow.shiftStart_tendsto_atBot X hlim).comp
      (hX.1.tendsto_atTop.comp (tendsto_add_atTop_nat M))
  let B := waitingTransportNashBudget (Module.finrank ℝ E) Y (A / NNReal.sqrt 1) (Tm / 1)
  refine ⟨ρ, noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-B) *
    (ρ / 2) ^ Module.finrank ℝ E, hρ, by
      have := noncollapseVolumeConstant_pos (Module.finrank ℝ E)
      positivity, ?_⟩
  filter_upwards [hcurv', hmem, htime.eventually (eventually_gt_nhds (by linarith only [hlo] :
      a + ρ ^ 2 < ((Z none).time : ℝ))),
    htime.eventually (eventually_lt_nhds (by linarith only [hhi] :
      ((Z none).time : ℝ) < -ρ ^ 2)),
    hstart.eventually (eventually_lt_atBot (min a (-(Tm : ℝ) - 2)))]
    with k hck hmk hk₁ hk₂ hsk
  set W := X (φ (k + M)) with hW
  have hss : W.shiftStart < a := hsk.trans_le (min_le_left _ _)
  have hsm : W.shiftStart < -(Tm : ℝ) - 2 := hsk.trans_le (min_le_right _ _)
  have heq : splittingStart W.T W.tolerance 1 = W.shiftStart + W.T := by
    rw [LimitRow.shiftStart_eq]; ring
  have hT : W.T ∈ W.D.carrier := W.window ⟨W.start_lt.le, le_rfl⟩
  have ht : W.T + ((Z (some k)).time : ℝ) ∈ W.D.carrier :=
    W.window ⟨by rw [heq]; linarith only [hss, hk₁, sq_nonneg ρ],
      by linarith only [hk₂, sq_nonneg ρ]⟩
  have hwait : splittingStart W.T W.tolerance 1 ≤ W.T - Tm - 2 * ((1 : ℝ≥0) : ℝ) := by
    rw [heq, NNReal.coe_one]; linarith only [hsm]
  have hN := pointedNashEntropy_ge_of_original_parabolicNeighborhood W.S W.interval
    W.regular W.flow W.kernel ⟨W.T, hT⟩ ⟨_, ht⟩ A Tm 1 one_pos W.window hwait
    (by simp) W.start_le_sub_one hρ (by simpa using hsmall) W.p
    (limitRowWindowRowPoint X φ R M a k (Z (some k))) (hmk hT ht _) W.entropy
  exact hchart X φ R M a k (Z (some k)) ρ B hρ hck
    (fun s hs => ⟨by linarith only [hs.1, hk₁], by linarith only [hs.2, hk₂]⟩)
    (by linarith only [hss, hk₁]) hN

end RicciFlow.Bamler.Structure
