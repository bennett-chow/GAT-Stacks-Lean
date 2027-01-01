/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528HeatDifferenceClaimSplit

/-! # Theorem 15.28(c) at `Δ ≥ 4`: the Claim at times outside the window, by re-windowing

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.28(c), l.5019–5078.

## Verdict on the J734 flag (`t ≤ a`)

The frozen Claim `Thm1528HeatDifferenceClaimStatement` and its three children
(`Thm1528HeatDifferenceClaimSplit.lean`) quantify over every `t < 0`, also `t ≤ a`, outside the
window `Ioo a 0` of their `Setting` hypothesis. **This is provable from the statements' own
hypotheses (verdict (a)), with no primed restatement of the frozen nodes:**

* the conclusions (of the Claim and of each child) mention only `R`, `t`, `f`, `K` and the chart
  data `hI hIn hc`: they do not depend on the window `(a, M)`;
* `IsLimitRowSlabLimit.exists_setting_restrict` (`RegularPartSliceEngineSetting.lean`, proved)
  gives, for every `a'`, a tail `M'` with `shiftStart < a'` on the tail and the window
  `Setting` at `(a', M')`, from `IsLimitRowSlabLimit` and `tolerance → 0` alone;
* the hypothesis `Thm1528NullSliceEveryStatement` is itself quantified over all windows.

So for `t < 0` take `a' := t - 1` (`thm1528_exists_window`); then `t ∈ Ioo a' 0`. Bamler's
`I_∞` is the whole time domain (Theorem 15.28(c) is "for all `t ∈ I_∞`", l.4997), and the window
is a device of the Lean setup, so this matches the source.

## Contents

* Window versions (`…WindowStatement`, hypothesis `t ∈ Ioo a 0` instead of `t < 0`) of the Claim
  and of its three children (C-approx), (C-cut), (C-tr). In the window the rows are defined at `t`
  (`shiftStart < a < t`) and (b) applies at `t` (`ν(ℛ_t \ ℛ*_t) = 0`), as the children need.
* `…_of_window`: each window version implies the frozen statement (re-windowing).
* `thm1528HeatDifferenceClaim_of_windowChildren`: the frozen Claim over the three window
  children, through J734's glue `thm1528HeatDifferenceClaim_of_children`.
* (C-tr) split (J747 task 2): (C-tr-a) `Thm1528TimewiseAeSubseqStatement` (Bamler II
  `Lem_pass_to_timewise`: time-wise convergence at almost every time after a subsequence) and
  (C-tr-σ) `Thm1528ClaimTestTransferTimewiseStatement` (steps (ii)–(iv) at one time-wise time,
  for any limit-row slab limit, no window); glue `thm1528ClaimTestTransfer_of_timewise` and
  `thm1528HeatDifferenceClaim_of_timewiseChildren`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open MeasureTheory.ProbabilityMeasure ProbabilityTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Re-windowing.** Along a limit-row slab limit with tolerances tending to zero, every time
`t < 0` lies in a window `Ioo a 0` with a tail `M` on which every slab starts below `a` and the
window `Setting` holds (`a = t - 1`, `IsLimitRowSlabLimit.exists_setting_restrict`). -/
theorem thm1528_exists_window [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) {t : ℝ} (ht : t < 0) :
    ∃ (a : ℝ) (M : ℕ), (∀ j, (Z (φ (j + M))).shiftStart < a) ∧
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) ∧ t ∈ Ioo a 0 := by
  obtain ⟨N, hN⟩ := hZ.exists_setting_restrict hlim (t - 1)
  obtain ⟨h1, h2⟩ := hN N le_rfl
  exact ⟨t - 1, N, h1, h2, by linarith, ht⟩

/-! ## Window versions -/

variable (E) in
/-- **(A-claim) in the window**: `Thm1528HeatDifferenceClaimStatement` for window times
`t ∈ Ioo a 0` only. -/
def Thm1528HeatDifferenceClaimWindowStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) ∈ Ioo a 0 → ∀ (f : R.flow.Slice t → ℝ) (K : ℝ),
        (∀ p : R.flow.Slice t, (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → |f p| ≤ K) →
        (∀ (p q : R.flow.Slice t) (hp : (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
          (hq : (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
          ENNReal.ofReal (f p - f q) ≤
            (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩) →
        ∃ v : ℕ → R.flow.Slice t → ℝ, (∀ k, Measurable (v k)) ∧
          (∃ B : ℝ, ∀ k z, |v k z| ≤ B) ∧
          (∀ (σ : R.times) (htσ : t < σ), (σ : ℝ) < 0 → ∀ y : R.flow.Slice σ,
            ∀ᵐ z ∂(R.flow.kernel t σ htσ.le y),
              Tendsto (fun k => v k z) atTop (𝓝 (thm1528RegularSliceIndicator R.flow t f z))) ∧
          ∀ᵐ σ : ℝ ∂(volume.restrict (Ioo (t : ℝ) 0)), ∀ (hσ : σ ∈ R.times)
            (htσ : t < (⟨σ, hσ⟩ : R.times)) (y' y'' : R.flow.Slice ⟨σ, hσ⟩),
            ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧ ∀ k,
              (∫ z, v k z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y')) -
                ∫ z, v k z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y'') ≤ c k * dist y' y''

variable (E) in
/-- **(C-approx) in the window**: `Thm1528SmoothLipschitzApproxStatement` for window times
`t ∈ Ioo a 0` only. -/
def Thm1528SmoothLipschitzApproxWindowStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) ∈ Ioo a 0 → ∀ (f : R.flow.Slice t → ℝ) (K : ℝ),
        (∀ p : R.flow.Slice t, (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → |f p| ≤ K) →
        (∀ (p q : R.flow.Slice t) (hp : (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
          (hq : (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
          ENNReal.ofReal (f p - f q) ≤
            (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩) →
        ∃ (u : ℕ → R.flow.regularPart → ℝ) (L : ℕ → ℝ), Tendsto L atTop (𝓝 1) ∧
          (∀ k, 0 < L k) ∧
          (∀ k, IsSliceSmoothWithGradientBound (R.flow.regularPartSpacetime hI hIn hc) t (u k)
            (fun _ => L k)) ∧
          (∀ k (z : R.flow.Slice t) (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
            |u k ⟨⟨t, z⟩, hz⟩| ≤ K + 1) ∧
          (∀ k, ∃ ρ : ℝ, ∀ (z z' : R.flow.Slice t)
            (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
            (hz' : (⟨t, z'⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
            u k ⟨⟨t, z⟩, hz⟩ ≠ 0 → u k ⟨⟨t, z'⟩, hz'⟩ ≠ 0 → dist z z' ≤ ρ) ∧
          ∀ (z : R.flow.Slice t) (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
            Tendsto (fun k => u k ⟨⟨t, z⟩, hz⟩) atTop (𝓝 (f z))

variable (E) in
/-- **(C-cut) in the window**: `Thm1528CutoffFamilyStatement` for window times `t ∈ Ioo a 0`
only (there (b) gives `ν_{y;t}(ℛ_t \ ℛ*_t) = 0`). -/
def Thm1528CutoffFamilyWindowStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) ∈ Ioo a 0 →
        ∃ η : ℕ → R.flow.regularPart → ℝ, (∀ m z, η m z ∈ Icc (0 : ℝ) 1) ∧
          (∀ (σ : R.times) (htσ : t < σ), (σ : ℝ) < 0 → ∀ y : R.flow.Slice σ,
            ∀ᵐ z ∂(R.flow.kernel t σ htσ.le y),
              ∀ hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart,
                Tendsto (fun m => η m ⟨⟨t, z⟩, hz⟩) atTop (𝓝 1)) ∧
          ∀ (u : R.flow.regularPart → ℝ) (L B : ℝ), 0 < L →
            IsSliceSmoothWithGradientBound (R.flow.regularPartSpacetime hI hIn hc) t u
              (fun _ => L) →
            (∀ (z : R.flow.Slice t) (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
              |u ⟨⟨t, z⟩, hz⟩| ≤ B) →
            (∃ ρ : ℝ, ∀ (z z' : R.flow.Slice t)
              (hz : (⟨t, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
              (hz' : (⟨t, z'⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
              u ⟨⟨t, z⟩, hz⟩ ≠ 0 → u ⟨⟨t, z'⟩, hz'⟩ ≠ 0 → dist z z' ≤ ρ) →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
              IsThm1528TestFunction R hI hIn hc t (thm1528CutoffProduct R t u (η m)) L ε

variable (E) in
/-- **(C-tr) in the window**: `Thm1528ClaimTestTransferStatement` for window times
`t ∈ Ioo a 0` only (there every row of the tail is defined at `t`, `shiftStart < a < t`). -/
def Thm1528ClaimTestTransferWindowStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) ∈ Ioo a 0 →
        ∀ᵐ σ : ℝ ∂(volume.restrict (Ioo (t : ℝ) 0)), ∀ (hσ : σ ∈ R.times)
          (htσ : t < (⟨σ, hσ⟩ : R.times)) (y' y'' : R.flow.Slice ⟨σ, hσ⟩), ∃ D : ℝ,
          ∀ (w : R.flow.Slice t → ℝ) (L ε : ℝ), 0 < L →
            IsThm1528TestFunction R hI hIn hc t w L ε →
            (∫ z, w z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y')) -
              ∫ z, w z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y'') ≤ L * (1 + D * ε) * dist y' y''

/-! ## Re-windowing: window versions imply the frozen statements -/

/-- The frozen Claim from its window version (re-windowing at `a' = t - 1`). -/
theorem thm1528HeatDifferenceClaim_of_window {n Δ : ℕ}
    (h : Thm1528HeatDifferenceClaimWindowStatement.{u} E n Δ) :
    Thm1528HeatDifferenceClaimStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ _ _ _ _ hI hIn hc t ht
  obtain ⟨a', M', hlt', hS', ht'⟩ := thm1528_exists_window hlim hZ ht
  exact h hnull hn hΔ h4 Y Z hlim φ R C hZ a' M' hlt' hS' hI hIn hc t ht'

/-- The frozen (C-approx) from its window version. -/
theorem thm1528SmoothLipschitzApprox_of_window {n Δ : ℕ}
    (h : Thm1528SmoothLipschitzApproxWindowStatement.{u} E n Δ) :
    Thm1528SmoothLipschitzApproxStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ _ _ _ _ hI hIn hc t ht
  obtain ⟨a', M', hlt', hS', ht'⟩ := thm1528_exists_window hlim hZ ht
  exact h hnull hn hΔ h4 Y Z hlim φ R C hZ a' M' hlt' hS' hI hIn hc t ht'

/-- The frozen (C-cut) from its window version. -/
theorem thm1528CutoffFamily_of_window {n Δ : ℕ}
    (h : Thm1528CutoffFamilyWindowStatement.{u} E n Δ) :
    Thm1528CutoffFamilyStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ _ _ _ _ hI hIn hc t ht
  obtain ⟨a', M', hlt', hS', ht'⟩ := thm1528_exists_window hlim hZ ht
  exact h hnull hn hΔ h4 Y Z hlim φ R C hZ a' M' hlt' hS' hI hIn hc t ht'

/-- The frozen (C-tr) from its window version. -/
theorem thm1528ClaimTestTransfer_of_window {n Δ : ℕ}
    (h : Thm1528ClaimTestTransferWindowStatement.{u} E n Δ) :
    Thm1528ClaimTestTransferStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ _ _ _ _ hI hIn hc t ht
  obtain ⟨a', M', hlt', hS', ht'⟩ := thm1528_exists_window hlim hZ ht
  exact h hnull hn hΔ h4 Y Z hlim φ R C hZ a' M' hlt' hS' hI hIn hc t ht'

/-- **The frozen Claim over the three window children**, through J734's glue
`thm1528HeatDifferenceClaim_of_children`. -/
theorem thm1528HeatDifferenceClaim_of_windowChildren {n Δ : ℕ}
    (happ : Thm1528SmoothLipschitzApproxWindowStatement.{u} E n Δ)
    (hcut : Thm1528CutoffFamilyWindowStatement.{u} E n Δ)
    (htr : Thm1528ClaimTestTransferWindowStatement.{u} E n Δ) :
    Thm1528HeatDifferenceClaimStatement.{u} E n Δ :=
  thm1528HeatDifferenceClaim_of_children (thm1528SmoothLipschitzApprox_of_window happ)
    (thm1528CutoffFamily_of_window hcut) (thm1528ClaimTestTransfer_of_window htr)

/-! ## (C-tr), split: time-wise times, then the transfer at one time-wise time

The source (l.5039–5041) first passes to a subsequence along which the convergence is time-wise
at almost every time (Bamler II, `Lem_pass_to_timewise`, `synthflow31-arxiv-2.tex` l.3514), and
then proves the bound at one such time `t*` by (ii) transplant, (iii) row gradient bound and
(iv) passage `i → ∞`. The conclusion of (C-tr) concerns `R` only, so the subsequence and its
correspondence are internal: (C-tr-σ) below is stated for every limit-row slab limit
`(φ', R, C')` with time-wise convergence at the given time, and needs no window. -/

variable (E) in
/-- **Child (C-tr-a): time-wise convergence at almost every time after a subsequence** (Bamler II,
Lemma `Lem_pass_to_timewise`, l.3514–3530, compact-interval form, `J = ∅`; about 80–150 lines
over the definition of `ConvergesWithinOnCompacts`). *Why true:* on `[-m, 0]` choose exceptional
sets `E_{m,i}` with `|E_{m,i}| → 0` from the convergence on compact time-intervals; a diagonal
subsequence gives `Σ_i |E_{m,i}| < ∞` for every `m`, and every time outside
`⋃_m ⋂_j ⋃_{i ≥ j} E_{m,i}` (a null set, Borel–Cantelli) is eventually admissible, i.e. the
convergence is time-wise there. -/
def Thm1528TimewiseAeSubseqStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ C' : MetricFlow.Correspondence.{u, u}
            (fun o => (limitRowFamily Z (φ ∘ ψ) R o).flow) (Iic (0 : ℝ)),
          IsLimitRowSlabLimit Z (φ ∘ ψ) R C' ∧
          ∀ᵐ σ : ℝ ∂(volume.restrict (Iio 0)),
            ConvergesWithinOnCompacts (limitRowFamily Z (φ ∘ ψ) R) C' {σ}

variable (E) in
/-- **Child (C-tr-σ): the transfer at one time-wise time** (l.5039–5078: steps (ii)–(iv) of
`Thm1528ClaimTestTransferStatement` at a time `σ = t*` of time-wise convergence; about 350–500
lines, to be split further along (ii) row transplant `w_i = w ∘ ψ_i⁻¹` on `supp w ⊆ U_i` with
row excess `∫ (|∇w_i| - L)₊ dg_{i,t} ≤ L ε + o(1)` (smooth convergence on compacts of `ℛ_t`);
(iii) on one row, `|∇u*_i| ≤ L + L ε sup K(x''', σ; ·, t)` along a minimizing time-`σ` geodesic
(`□|∇u*| ≤ 0`, Bamler I Gaussian kernel bound, Nash entropy bounded below via `Y`), hence
`∫ w_i dν_{x'_i;t} - ∫ w_i dν_{x''_i;t} ≤ L (1 + D ε) d^i_σ(x'_i, x''_i)` with `D` depending on
`σ - t`, `Y`, `n` and a bound for `d^i_σ(x'_i, x''_i)`; (iv) row points `x'_i → y'`,
`x''_i → y''` within the correspondence at the time-wise time `σ`, `d^i_σ → d_σ`, and
`∫ w_i dν_{x'_i;t} → ∫ w dν_{y';t}` (the rows converge on `ℛ_t` and `w` has compact support in
`ℛ_t`)). For `t < σ < 0` at which the convergence along `(φ, C)` is time-wise, and
`y', y'' ∈ X_σ`, there is `D` with `∫ w dν_{y';t} - ∫ w dν_{y'';t} ≤ L (1 + D ε) d_σ(y', y'')`
for every `(L, ε)`-test function `w`, `0 < L`. -/
def Thm1528ClaimTestTransferTimewiseStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) < 0 → ∀ (σ : ℝ) (hσ : σ ∈ R.times)
        (htσ : t < (⟨σ, hσ⟩ : R.times)), σ < 0 →
        ConvergesWithinOnCompacts (limitRowFamily Z φ R) C {σ} →
        ∀ (y' y'' : R.flow.Slice ⟨σ, hσ⟩), ∃ D : ℝ,
          ∀ (w : R.flow.Slice t → ℝ) (L ε : ℝ), 0 < L →
            IsThm1528TestFunction R hI hIn hc t w L ε →
            (∫ z, w z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y')) -
              ∫ z, w z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y'') ≤ L * (1 + D * ε) * dist y' y''

/-- **The frozen (C-tr) over (C-tr-a) and (C-tr-σ):** pass to the subsequence of (C-tr-a); at
almost every `σ ∈ (t, 0)` the convergence along it is time-wise, and (C-tr-σ) applies there. -/
theorem thm1528ClaimTestTransfer_of_timewise {n Δ : ℕ}
    (hae : Thm1528TimewiseAeSubseqStatement.{u} E)
    (hσ : Thm1528ClaimTestTransferTimewiseStatement.{u} E n Δ) :
    Thm1528ClaimTestTransferStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ _ _ _ _ hI hIn hc t ht
  obtain ⟨ψ, -, C', hZ', htw⟩ := hae Y Z hlim φ R C hZ
  have htw' := ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Iio_self : Ioo (t : ℝ) 0 ⊆ Iio 0) htw
  filter_upwards [ae_restrict_mem measurableSet_Ioo, htw'] with σ hmem hσtw
  intro hσR htσ y' y''
  exact hσ hnull hn hΔ h4 Y Z hlim (φ ∘ ψ) R C' hZ' hI hIn hc t ht σ hσR htσ hmem.2 hσtw y' y''

/-- The window (C-tr) over (C-tr-a) and (C-tr-σ). -/
theorem thm1528ClaimTestTransferWindow_of_timewise {n Δ : ℕ}
    (hae : Thm1528TimewiseAeSubseqStatement.{u} E)
    (hσ : Thm1528ClaimTestTransferTimewiseStatement.{u} E n Δ) :
    Thm1528ClaimTestTransferWindowStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht
  exact thm1528ClaimTestTransfer_of_timewise hae hσ hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS
    hI hIn hc t ht.2

/-- **The frozen Claim over (C-approx), (C-cut) in the window, (C-tr-a) and (C-tr-σ).** -/
theorem thm1528HeatDifferenceClaim_of_timewiseChildren {n Δ : ℕ}
    (happ : Thm1528SmoothLipschitzApproxWindowStatement.{u} E n Δ)
    (hcut : Thm1528CutoffFamilyWindowStatement.{u} E n Δ)
    (hae : Thm1528TimewiseAeSubseqStatement.{u} E)
    (hσ : Thm1528ClaimTestTransferTimewiseStatement.{u} E n Δ) :
    Thm1528HeatDifferenceClaimStatement.{u} E n Δ :=
  thm1528HeatDifferenceClaim_of_children (thm1528SmoothLipschitzApprox_of_window happ)
    (thm1528CutoffFamily_of_window hcut) (thm1528ClaimTestTransfer_of_timewise hae hσ)

end RicciFlow.Bamler.Structure
