/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowStarCoverPrimeProof
import RicciFlow.Bamler.Structure.NashFloorRow

/-! # Child A of `NashRowStarCoverStatement'`: a positive `liminf r_Rm` gives `ℛ*`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_rrm_RRstar_conv` (a)
(l.4772–4779), along the GIVEN sequence, in the general setting `Setting P C W` with
restriction-branch rows of bounded pole times.

* `nashRowLiminfRadiusSmooth'`: `NashRowLiminfRadiusSmoothStatement' E`. A positive `liminf`
  of the row radii `r_Rm(X_k)` gives a real `c > 0` with `r_Rm(X_k) ≥ c` for large `k`; the
  radius-floor form `rowRadiusFloorSmooth'` (`NashFloorRow.lean`, proved through the uniform Nash
  floor `nashSupportRowUniformNashFloor`, the row charts `NashSupportRow'.exists_rowRegularChart`
  and Definition 9.20 `isSmoothAt_of_eventually_chart_bounds`) applies to the family
  `extend z X`.
* `nashRowStarCover'_of_sublevelCover`, `nashRowStarCover'_of_spineLeaves_sublevelCover`,
  `nashRowStarCover'_euclidean_of_spineLeaves_sublevelCover`: `NashRowStarCoverStatement'`
  over child B alone (with Assumption 15.6 at `Δ = 3`, or the spine leaves).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Child A, proved** (`Cl_rrm_RRstar_conv` (a) along the given sequence): if row points
`X_k` converge to a limit point `z` strictly below a later limit time within `C` and
`liminf r_Rm(X_k) > 0`, then `z ∈ ℛ*`. A real `c` with `0 < c < liminf r_Rm(X_k)` is an
eventual radius floor, and `rowRadiusFloorSmooth'` applies to `extend z X`. -/
theorem nashRowLiminfRadiusSmooth' : NashRowLiminfRadiusSmoothStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z hz X hconv hpos
  obtain ⟨c, -, hc0, hclt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hpos
  have hev : ∀ᶠ k in atTop, ENNReal.ofReal c ≤ (ρ k).radius (X k) :=
    (eventually_lt_of_lt_liminf hclt).mono fun _ hk => hk.le
  obtain ⟨s, hs, hlt⟩ := hz
  exact rowRadiusFloorSmooth' P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop (extend z X)
    ⟨s, (P none).subset hs, hlt⟩ hconv c (ENNReal.ofReal_pos.1 hc0) hev

/-- **Theorem 15.28(a) for `𝒮*` of the given sequence, primed rows, over child B alone**
(and Assumption 15.6 at `Δ = 3`). -/
theorem nashRowStarCover'_of_sublevelCover
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3)
    (hB : NashRowOriginalRadiusSublevelCoverStatement'.{u} E) :
    NashRowStarCoverStatement'.{u} E :=
  nashRowStarCover'_of_children hcsr nashRowLiminfRadiusSmooth' hB

/-- **The same over the three general-`n` spine leaves and child B.** -/
theorem nashRowStarCover'_of_spineLeaves_sublevelCover
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hcover : NashRowOriginalRadiusSublevelCoverStatement'.{u} E) :
    NashRowStarCoverStatement'.{u} E :=
  nashRowStarCover'_of_spineLeaves hA hC hDevWA nashRowLiminfRadiusSmooth' hcover

/-- **The binder `hstar` of `thm1560Worldline_four_of_leaves`** (`E = ℝⁿ`, every `n`) over the
spine leaves and child B in every dimension. -/
theorem nashRowStarCover'_euclidean_of_spineLeaves_sublevelCover
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hcover : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowOriginalRadiusSublevelCoverStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)) :=
  nashRowStarCover'_euclidean_of_spineLeaves hA hC hDevWA
    (fun _ _ => nashRowLiminfRadiusSmooth') hcover

end RicciFlow.Bamler.Structure
