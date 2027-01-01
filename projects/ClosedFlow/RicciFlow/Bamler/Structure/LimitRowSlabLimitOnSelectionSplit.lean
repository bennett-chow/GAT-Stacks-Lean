/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnRadiusSelectionProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarChart

/-! # (W2a) and (W2b) on a window limit, split over a shared comparison

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16(a) (`Lem_tdrrm`(a),
l.4741–4745), `Cl_rrm_RRstar_conv` (l.4777–4791), `Cl_rrm_conv_pt` (l.4794–4810) and the
extension claim (l.4834–4860), in the setting l.4471–4480 with `I_∞ = (-S, 0]`.

The children (W2a) `LimitRowSlabLimitOnPointSelectionStatement` and (W2b)
`LimitRowSlabLimitOnExtensionStatement` of `LimitRowSlabLimitOnRadiusSelectionProof.lean` are
closed here over named children, following the proved full-slab route
(`selbrPointSelection_of_compare`, `selbrExtension_of_compare`,
`Thm1528WindowSelectionProof.lean`):

* (Real) `LimitRowWindowChartRealizationOnStatement` — the window (`…On`) form of
  `LimitRowWindowChartRealizationStatement`; shared infrastructure for (Cmp) and (W4);
* (Cmp) `LimitRowSlabLimitOnCompareStatement` — the window comparison (Claim 15.17 across
  windows) in hereditary form; shared by (W2a) and (W2b);
* (Fam) `LimitRowSlabLimitOnFamilyExtensionStatement` — the single-family extension claim on
  one window; (W2b) only.

## Proved here

* `limitRowWindowChartRealizationOn_of_children` — (Real) ⇐ (Real-1)
  `LimitRowWindowRowChartOnStatement` + (Real-2) `LimitRowWindowParabolicNeighborhoodOnStatement`
  (the waiting-time Nash budget at scale `δ = min 1 ((S - T_m) / 2)`; no `tolerance → 0`);
* `limitRowSlabLimitOn_exists_window_family` — a window family converging to a point of
  negative time on the window `((t(z) - S) / 2, 0)` of tail `0` (W1 gives the `Setting`; no tail
  is discarded since every row covers `[-S, 0]`);
* `limitRowSlabLimitOnPointSelection_of_compare` — (W2a) ⇐ (Cmp);
* `limitRowSlabLimitOnExtension_of_children` — (W2b) ⇐ (Cmp) + (Fam);
* `limitRowSlabLimitOnRadiusSelection_of_compare_family` — (W2) ⇐ (Cmp) + (Fam).

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*`, `Lem_tdrrm`(g), `BoxesTwoSixteenEighteenSweep`,
`NashRowStarCoverGlue`, `Box216BridgeTransport` or `Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (Real): chart realization of Definition 9.20 on a window of a limit over
`(-S, 0]`** (sibling of `LimitRowWindowChartRealizationStatement`, Bamler III l.5304,
`Lem_tdrrm`). Row points converging within the window correspondence with curvature radii of
positive `liminf` carry, for large `k`, regular charts of the window rows with the bounds of
Definition 9.20 at one scale.
*Source:* l.5304 and l.5277 (`Lem_conv_P_star`, `Prop_NN_variation_bound`).
*Why true:* the proof of `limitRowWindowChartRealization_of_children`
(`LimitRowRegularStarChart.lean:132`) on the window, with two changes. (i) The P-star step
(`limitRowWindowParabolicNeighborhood`, `LimitRowRegularStarParabolic.lean:118`) gives
`Tm = -a < S`; its only use of `R.times = Iic 0` is `u ∈ R.times` for `u ∈ [a₁, τ] ⊂ (-S, 0]`
and the singleton-slice Wasserstein bound, both available over `(-S, 0]`. (ii) The waiting-time
Nash budget (`pointedNashEntropy_ge_of_original_parabolicNeighborhood`) is used at the scale
`δ = min 1 ((S + a) / 2) > 0` instead of `1`: `hwait` is
`Tᵢ - εᵢ⁻¹ ≤ Tᵢ + a - 2δ`, true since `-a + 2δ ≤ S < εᵢ⁻¹`, so `tolerance → 0` (used in the
full-slab proof only for `shiftStart → -∞`) is not needed; `shiftStart < -S < a` is W1.
The row chart (`LimitRowWindowRowChartStatement`) is about the `some k` windows only, which do
not depend on the limit pair `R`.
*Size:* 150–250 (port of the glue, ~60, and of the P-star step, ~90). -/
def LimitRowWindowChartRealizationOnStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C → ∀ (a : ℝ) (M : ℕ), -S < a →
    Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ W : ∀ o, (limitRowWindowOn Z φ R M a o).flow.SpaceTime,
      (limitRowWindowCorrespondenceOn Z φ R C M a).PointConvergesWithin
        (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0) →
      0 < liminf (fun k => curvatureRadius (Z (φ (k + M))).S
        (limitRowWindowRowPointOn Z φ R M a k (W (some k)))
        ((Z (φ (k + M))).T + (W (some k)).time)) atTop →
      ∃ r α : ℝ, 0 < r ∧ 0 < α ∧ ∀ᶠ k in atTop,
        ∃ (ψ : (limitRowWindowOn Z φ R M a (some k)).flow.RegularChart) (y : ψ.Carrier)
          (ht : ((W (some k)).time : ℝ) ∈ ψ.times),
          ψ.toSpaceTime (y, ⟨_, ht⟩) = W (some k) ∧
          (ψ.toChartFlow y (W (some k)).time).Bounds r α ∧
          Icc (((W (some k)).time : ℝ) - r ^ 2) ((W (some k)).time + r ^ 2) ⊆ ψ.openTimes

variable (E) in
/-- **Child (Cmp): the window comparison in hereditary form** (Claim 15.17(a),(b) across
windows; sibling of `SelbrCompare` / `Thm1528WindowCompareStatement`). Along a strict
subsequence `κ`, let `X` be a family converging to `z` within the window `(a, 0)`, `-S < a`, of
tail `0`, and let its row curvature scales converge to `v` along a strict `ρ`. Then along every
further subsequence of `κ ∘ ρ`, on every window `(a', 0)`, `-S < a'`, of every tail, every
family converging to `z` has row curvature scales converging to `v`.
In TeX: $r_{\mathrm{Rm}}(x_i) \to v$ along $\kappa\circ\rho$ and $x'_i \to z$ within
$(a', 0)$ give $r_{\mathrm{Rm}}(x'_i) \to v$ along $\kappa\circ\rho\circ\sigma$.
*Source:* `Cl_rrm_conv_pt` (a),(b), l.4794–4810; `Cl_rrm_RRstar_conv` (a),(b), l.4777–4791.
*Why true:* `X ∘ ρ ∘ σ` (read along the indices `ρ (σ k)`; transport as in
`limitRowWindowConvOn_of_shift`) is a window family of `κ ∘ ρ ∘ σ` with radii → `v`. Then
`selbrCompare_of_starCompare` on the window: if another family had radii with a subsequential
limit `w ≠ v`, the nonzero one of `v, w` puts `z` in `ℛ*` of its window (positive `liminf`,
(Real), `isSmoothAt_of_eventually_chart_bounds`), and at a point of `ℛ*` two families have the
same `liminf`/`limsup` of radii (the window star comparison: smooth convergence charts on the
common window `(max a a', 0)`, `r_Rm` `1`-Lipschitz with `|∂_t r_Rm²| ≤ C(n)`).
*Size:* 300+ in total; split first into the reindexing (~60), the compare glue over a window
star comparison and (Real) (~90, port of `selbrCompare_of_starCompare`), and the window star
comparison (~200, sibling of `Thm1528WindowStarCompareStatement`). -/
def LimitRowSlabLimitOnCompareStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (z : R.flow.SpaceTime) (a : ℝ), -S < a →
    ∀ (hsw : (z.time : ℝ) ∈ Ioo a 0)
      (X : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R 0 a o).flow.SpaceTime),
      X none = limitRowWindowPointOn Z (φ ∘ κ) R 0 a z.time.2 hsw z.point →
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R (limitRowSubseqCorrespondenceOn Z φ R C κ)
          0 a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
          (∅ ∩ Ioo a 0) →
    ∀ ρ : ℕ → ℕ, StrictMono ρ → ∀ v : ℝ≥0∞,
      Tendsto ((fun j => curvatureRadius (Z ((φ ∘ κ) (j + 0))).S
          (limitRowWindowRowPointOn Z (φ ∘ κ) R 0 a j (X (some j)))
          ((Z ((φ ∘ κ) (j + 0))).T + (X (some j)).time)) ∘ ρ) atTop (𝓝 v) →
      Hered (LimitRowWindowConvOn Z φ S R C) (κ ∘ ρ) z v

variable (E) in
/-- **Child (Fam): the extension claim on one window** (sibling of `SelbrFamilyExtension` /
`Thm1528WindowFamilyExtensionStatement`). There is a countable `Q ⊆ 𝒳` such that along every
strict subsequence `κ` with hereditary window values on `Q`, every point `z` of negative time
is the limit of one family within a window `(a, 0)`, `-S < a`, of tail `0`, whose row curvature
scales converge along `κ`.
In TeX: $Q \subset \mathcal R$ countable dense; $\tilde r_{\mathrm{Rm}}$ on $Q$ determines
$\lim r_{\mathrm{Rm}}(x_i)$ for $x_i \to z$.
*Source:* l.4815 (choice of `Q`) and l.4834–4860.
*Why true:* `thm1528WindowFamilyExtension` (`Thm1528WindowChildrenClosed.lean:25`) on the window
`((t(z) - S) / 2, 0)` of tail `0` (W1 gives its `Setting`): `Q` countable dense in `ℛ`; at
`z ∈ ℛ*(κ)` the radius modulus (l.4836–4846) against a nearby `q ∈ Q` gives
`limsup ≤ liminf + ε`; off `ℛ*(κ)` the value is `0` (`SYNConvParabNbhd`, l.4848–4859, and
`Cl_rrm_RRstar_conv` (a), i.e. (Real)).
*Size:* 200–400 (port of `thm1528WindowFamilyExtension_of_children`; split first). -/
def LimitRowSlabLimitOnFamilyExtensionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C →
    ∃ Q : Set R.flow.SpaceTime, Q.Countable ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
      (∀ q ∈ Q, ∃ v : ℝ≥0∞, Hered (LimitRowWindowConvOn Z φ S R C) κ q v) →
      ∀ z : R.flow.SpaceTime, (z.time : ℝ) < 0 →
        ∃ (a : ℝ) (_ : -S < a) (hsw : (z.time : ℝ) ∈ Ioo a 0)
          (X : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R 0 a o).flow.SpaceTime),
          X none = limitRowWindowPointOn Z (φ ∘ κ) R 0 a z.time.2 hsw z.point ∧
          (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
              (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a).PointConvergesWithin
              (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) ∧
          ∃ v : ℝ≥0∞, Tendsto (fun j => curvatureRadius (Z ((φ ∘ κ) (j + 0))).S
            (limitRowWindowRowPointOn Z (φ ∘ κ) R 0 a j (X (some j)))
            ((Z ((φ ∘ κ) (j + 0))).T + (X (some j)).time)) atTop (𝓝 v)

/-! ## (Real) over a row chart and a P-star step -/

variable (E) in
/-- **Child (Real-1): one row chart on a window** (sibling of `LimitRowWindowRowChartStatement`,
Bamler II §9 introduction and Bamler I Theorem 6.1). The statement only reads the `some k`
window rows, which do not depend on the limit pair `R`.
*Why true:* the proof of `limitRowWindowRowChart` (`LimitRowWindowRowChart.lean`) verbatim, the
`some k` windows of `limitRowWindowOn` and `limitRowWindow` being the same restricted slab pairs.
*Size:* 30–200 (re-instantiation, or a copy of the 205-line proof). -/
def LimitRowWindowRowChartOnStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y)
    (φ : ℕ → ℕ) {A : Set ℝ} (R : MetricFlowPair.{0} A) (M : ℕ) (a : ℝ) (k : ℕ)
    (z : (limitRowWindowOn Z φ R M a (some k)).flow.SpaceTime) (ρ B : ℝ), 0 < ρ →
    ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * ρ) < curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPointOn Z φ R M a k z) ((Z (φ (k + M))).T + z.time) →
    Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ Ioo a 0 →
    (Z (φ (k + M))).shiftStart < z.time - ρ ^ 2 →
    -B ≤ pointedNashEntropy (Z (φ (k + M))).S.base.metric (Z (φ (k + M))).K
      ((Z (φ (k + M))).T + z.time - ρ ^ 2) ((Z (φ (k + M))).T + z.time)
      (limitRowWindowRowPointOn Z φ R M a k z) →
    ∃ (ψ : (limitRowWindowOn Z φ R M a (some k)).flow.RegularChart) (y : ψ.Carrier)
      (ht : (z.time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (y, ⟨_, ht⟩) = z ∧
      (ψ.toChartFlow y z.time).Bounds ρ (noncollapseVolumeConstant (Module.finrank ℝ E) *
        Real.exp (-B) * (ρ / 2) ^ Module.finrank ℝ E) ∧
      Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ ψ.openTimes

variable (E) in
/-- **Child (Real-2): `Lem_conv_P_star` on a window of a limit over `(-S, 0]`** (sibling of
`LimitRowWindowParabolicNeighborhoodStatement`, Bamler III l.5277). Points converging within
the window correspondence lie, for large `k`, in one P-star neighbourhood
`P*(p, T; A, -T_m, 0)` of the pole of the original rows, with `T_m < S`.
*Why true:* the proof of `limitRowWindowParabolicNeighborhood`
(`LimitRowRegularStarParabolic.lean:118`) gives `T_m = -a < S`; it reads `R.times = Iic 0` only
for `u ∈ R.times`, `u ∈ [a₁, τ] ⊂ (-S, 0]`, and in the singleton-slice Wasserstein bound
`exists_wassersteinOnePrimal_conjugate_kernel_lt` (to be read over `(-S, 0]`).
*Size:* 100–150. -/
def LimitRowWindowParabolicNeighborhoodOnStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{0} E Y) (S : ℝ),
    (∀ k, S < (Z k).tolerance⁻¹) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{0} (Ioc (-S) 0))
      (C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
        (Ioc (-S) 0)),
    IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C → ∀ (a : ℝ) (M : ℕ), -S < a →
    Setting (limitRowWindowOn Z φ R M a) (limitRowWindowCorrespondenceOn Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ W : ∀ o, (limitRowWindowOn Z φ R M a o).flow.SpaceTime,
      (limitRowWindowCorrespondenceOn Z φ R C M a).PointConvergesWithin
        (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0) →
      ∃ A Tm : ℝ≥0, (Tm : ℝ) < S ∧ ∀ᶠ k in atTop,
        ∀ (hT : (Z (φ (k + M))).T ∈ (Z (φ (k + M))).D.carrier)
          (ht : (Z (φ (k + M))).T + (W (some k)).time ∈ (Z (φ (k + M))).D.carrier)
          (hb : (Z (φ (k + M))).T - Tm ∈ (Z (φ (k + M))).D.carrier),
          (⟨⟨_, ht⟩, limitRowWindowRowPointOn Z φ R M a k (W (some k))⟩ :
            (metricFlowOfRicciFlowOn (Z (φ (k + M))).interval (Z (φ (k + M))).flow
              (Z (φ (k + M))).kernel).SpaceTime) ∈
            (metricFlowOfRicciFlowOn (Z (φ (k + M))).interval (Z (φ (k + M))).flow
              (Z (φ (k + M))).kernel).parabolicNeighborhood
              ⟨⟨_, hT⟩, (Z (φ (k + M))).p⟩ A Tm 0 hb

/-- A positive `liminf` gives one scale below it, below `δ` and below the two window margins
(a public copy of the private `exists_scale_of_liminf_pos` of `LimitRowRegularStarChart`). -/
theorem limitRowOn_exists_scale_of_liminf_pos {f : ℕ → ℝ≥0∞}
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

/-- **(Real) over (Real-1) and (Real-2)** (port of `limitRowWindowChartRealization_of_children`).
The waiting-time Nash budget is used at the scale `δ = min 1 ((S - T_m) / 2)`, so the waiting
condition `Tᵢ - εᵢ⁻¹ ≤ Tᵢ - T_m - 2δ` follows from `S < εᵢ⁻¹`; `tolerance → 0` is not used. -/
theorem limitRowWindowChartRealizationOn_of_children
    (hchart : LimitRowWindowRowChartOnStatement E)
    (hnbhd : LimitRowWindowParabolicNeighborhoodOnStatement E) :
    LimitRowWindowChartRealizationOnStatement E := by
  intro _ Y X S hS φ R C hX a M hSa hSet Z hconv hcurv
  obtain ⟨A, Tm, hTmS, hmem⟩ := hnbhd X S hS φ R C hX a M hSa hSet Z hconv
  have hta : a < ((Z none).time : ℝ) := (Z none).time.2.1.2.1
  have ht0 : ((Z none).time : ℝ) < 0 := (Z none).time.2.1.2.2
  set d : ℝ := min 1 ((S - Tm) / 2) with hd_def
  have hd : 0 < d := lt_min one_pos (by linarith)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : 2 * d ≤ S - Tm := by
    have := min_le_right (1 : ℝ) ((S - Tm) / 2)
    linarith
  let δ : ℝ≥0 := ⟨d, hd.le⟩
  have hδ : 0 < δ := NNReal.coe_pos.mp hd
  obtain ⟨ρ, hρ, hsmall, hlo, hhi, hcurv'⟩ := limitRowOn_exists_scale_of_liminf_pos hcurv
    (NeZero.pos (Module.finrank ℝ E)) hta ht0 hd
  have htime : Tendsto (fun k => ((Z (some k)).time : ℝ)) atTop (𝓝 ((Z none).time : ℝ)) :=
    hconv.1
  let B := waitingTransportNashBudget (Module.finrank ℝ E) Y (A / NNReal.sqrt δ) (Tm / δ)
  refine ⟨ρ, noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-B) *
    (ρ / 2) ^ Module.finrank ℝ E, hρ, by
      have := noncollapseVolumeConstant_pos (Module.finrank ℝ E)
      positivity, ?_⟩
  filter_upwards [hcurv', hmem, htime.eventually (eventually_gt_nhds (by linarith only [hlo] :
      a + ρ ^ 2 < ((Z none).time : ℝ))),
    htime.eventually (eventually_lt_nhds (by linarith only [hhi] :
      ((Z none).time : ℝ) < -ρ ^ 2))]
    with k hck hmk hk₁ hk₂
  set W := X (φ (k + M)) with hW
  have hinv : S < W.tolerance⁻¹ := hS (φ (k + M))
  have hss : W.shiftStart < a := by
    rw [LimitRow.shiftStart_eq_neg_inv]
    linarith
  have heq : splittingStart W.T W.tolerance 1 = W.shiftStart + W.T := by
    rw [LimitRow.shiftStart_eq]; ring
  have hT : W.T ∈ W.D.carrier := W.window ⟨W.start_lt.le, le_rfl⟩
  have ht : W.T + ((Z (some k)).time : ℝ) ∈ W.D.carrier :=
    W.window ⟨by rw [heq]; linarith only [hss, hk₁, sq_nonneg ρ],
      by linarith only [hk₂, sq_nonneg ρ]⟩
  have hwait : splittingStart W.T W.tolerance 1 ≤ W.T - Tm - 2 * (δ : ℝ) := by
    rw [heq, LimitRow.shiftStart_eq_neg_inv]
    change -W.tolerance⁻¹ + W.T ≤ W.T - Tm - 2 * d
    linarith
  have hN := pointedNashEntropy_ge_of_original_parabolicNeighborhood W.S W.interval
    W.regular W.flow W.kernel ⟨W.T, hT⟩ ⟨_, ht⟩ A Tm δ hδ W.window hwait
    (show (δ : ℝ) ≤ 1 from hd1) W.start_le_sub_one hρ hsmall W.p
    (limitRowWindowRowPointOn X φ R M a k (Z (some k))) (hmk hT ht _) W.entropy
  exact hchart X φ R M a k (Z (some k)) ρ B hρ hck
    (fun s hs => ⟨by linarith only [hs.1, hk₁], by linarith only [hs.2, hk₂]⟩)
    (by linarith only [hss, hk₁]) hN

/-! ## Proved pieces -/

/-- **The window clause is vacuous at the pole slice**: no window `(a, 0)` contains a time
`≥ 0`. -/
theorem limitRowWindowConvOn_of_time_nonneg [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {φ : ℕ → ℕ} {S : ℝ} {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)} (κ : ℕ → ℕ) {z : R.flow.SpaceTime} (hz : ¬ (z.time : ℝ) < 0)
    (v : ℝ≥0∞) : LimitRowWindowConvOn Z φ S R C κ z v := by
  intro _ _ _ _ hsw
  exact absurd hsw.2 hz

/-- **A window family at a point of negative time.** Along a strict subsequence `κ`, a point
`z` with `t(z) < 0` is the limit of a family within the window `((t(z) - S) / 2, 0)` of tail
`0` (`exists_pointConvergesWithin_of_full_times` with the `Setting` of W1). -/
theorem limitRowSlabLimitOn_exists_window_family [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{0} E Y} {S : ℝ} (hS : ∀ k, S < (Z k).tolerance⁻¹) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{0} (Ioc (-S) 0)}
    {C : MetricFlow.Correspondence.{0, 0} (fun o => (limitRowFamilyOn Z φ R o).flow)
      (Ioc (-S) 0)} (hZ : IsLimitRowSlabLimitOn Z φ (Ioc (-S) 0) R C) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) {z : R.flow.SpaceTime} (hz : (z.time : ℝ) < 0) :
    ∃ (a : ℝ) (_ : -S < a) (hsw : (z.time : ℝ) ∈ Ioo a 0)
      (X : ∀ o, (limitRowWindowOn Z (φ ∘ κ) R 0 a o).flow.SpaceTime),
      X none = limitRowWindowPointOn Z (φ ∘ κ) R 0 a z.time.2 hsw z.point ∧
      (limitRowWindowCorrespondenceOn Z (φ ∘ κ) R
          (limitRowSubseqCorrespondenceOn Z φ R C κ) 0 a).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) := by
  have hzS : -S < (z.time : ℝ) := (R.subset z.time.2).1
  set a : ℝ := ((z.time : ℝ) - S) / 2 with ha_def
  have hSa : -S < a := by rw [ha_def]; linarith
  have hsw : (z.time : ℝ) ∈ Ioo a 0 := ⟨by rw [ha_def]; linarith, hz⟩
  obtain ⟨hlt, hSet⟩ := limitRowSlabLimitOnSetting (E := E) Z S hS (φ ∘ κ) R _
    (isLimitRowSlabLimitOn_subseq hZ hκ) a hSa.le 0
  have hne : ∀ k, ((limitRowWindowOn Z (φ ∘ κ) R 0 a (some k)).times).Nonempty :=
    fun k => ⟨z.time, hSet.fullyDefined (some k)
      ⟨⟨((hlt k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  obtain ⟨X, hX, hconv, -⟩ := hSet.converges.exists_pointConvergesWithin_of_full_times
    (hSet.ordConnected none) (fun k => hSet.fullyDefined (some k)) hne hSet.hConcentrated
    (limitRowWindowPointOn Z (φ ∘ κ) R 0 a z.time.2 hsw z.point)
  exact ⟨a, hSa, hsw, X, hX, hconv⟩

/-! ## The glues -/

/-- **(W2a) over (Cmp)** (`Cl_rrm_conv_pt` in hereditary window form; port of
`selbrPointSelection_of_compare`). At `t(z) = 0` the clause is vacuous. Otherwise take one
window family `X` of `κ` converging to `z` (`limitRowSlabLimitOn_exists_window_family`) and `ρ`
along which its radii converge to some `v` (`[0, ∞]` is sequentially compact); (Cmp) gives the
hereditary clause along `κ ∘ ρ`. -/
theorem limitRowSlabLimitOnPointSelection_of_compare
    (hcmp : LimitRowSlabLimitOnCompareStatement E) :
    LimitRowSlabLimitOnPointSelectionStatement E := by
  intro _ Y Z S hS φ R C hZ κ hκ z
  by_cases hz : (z.time : ℝ) < 0
  swap
  · exact ⟨id, strictMono_id, 0, fun σ _ => limitRowWindowConvOn_of_time_nonneg _ hz 0⟩
  obtain ⟨a, hSa, hsw, X, hX, hconv⟩ := limitRowSlabLimitOn_exists_window_family hS hZ hκ hz
  obtain ⟨v, ρ, hρ, hv⟩ := CompactSpace.tendsto_subseq (fun j =>
    curvatureRadius (Z ((φ ∘ κ) (j + 0))).S
      (limitRowWindowRowPointOn Z (φ ∘ κ) R 0 a j (X (some j)))
      ((Z ((φ ∘ κ) (j + 0))).T + (X (some j)).time))
  exact ⟨ρ, hρ, v, hcmp Z S hS φ R C hZ κ hκ z a hSa hsw X hX hconv ρ hρ v hv⟩

/-- **(W2b) over (Cmp) and (Fam)** (port of `selbrExtension_of_compare`). At a point of
negative time (Fam) gives one window family with radii converging to `v` along `κ`, and (Cmp)
with `ρ = σ = id` spreads `v` to every window of every tail; at the pole slice the clause is
vacuous. -/
theorem limitRowSlabLimitOnExtension_of_children
    (hcmp : LimitRowSlabLimitOnCompareStatement E)
    (hfam : LimitRowSlabLimitOnFamilyExtensionStatement E) :
    LimitRowSlabLimitOnExtensionStatement E := by
  intro _ Y Z S hS φ R C hZ
  obtain ⟨Q, hQ, hQe⟩ := hfam Z S hS φ R C hZ
  refine ⟨Q, hQ, fun κ hκ hq => ?_⟩
  have key : ∀ z, ∃ v, LimitRowWindowConvOn Z φ S R C κ z v := by
    intro z
    by_cases hz : (z.time : ℝ) < 0
    · obtain ⟨a, hSa, hsw, X, hX, hconv, v, hv⟩ := hQe κ hκ hq z hz
      exact ⟨v, hcmp Z S hS φ R C hZ κ hκ z a hSa hsw X hX hconv id strictMono_id v hv id
        strictMono_id⟩
    · exact ⟨0, limitRowWindowConvOn_of_time_nonneg κ hz 0⟩
  choose rad hrad using key
  exact ⟨rad, hrad⟩

/-- **(W2) over (Cmp) and (Fam)**: `limitRowSlabLimitOnRadiusSelection_of_children` with the
two glues above. -/
theorem limitRowSlabLimitOnRadiusSelection_of_compare_family
    (hcmp : LimitRowSlabLimitOnCompareStatement E)
    (hfam : LimitRowSlabLimitOnFamilyExtensionStatement E) :
    LimitRowSlabLimitOnRadiusSelectionStatement E :=
  limitRowSlabLimitOnRadiusSelection_of_children
    (limitRowSlabLimitOnPointSelection_of_compare hcmp)
    (limitRowSlabLimitOnExtension_of_children hcmp hfam)

end RicciFlow.Bamler.Structure
