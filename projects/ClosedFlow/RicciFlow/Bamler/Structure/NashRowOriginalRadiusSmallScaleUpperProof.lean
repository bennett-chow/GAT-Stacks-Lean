/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowOriginalRadiusSublevelCoverProof

/-! # Child B1 (`r_*` bounds the small-scale upper limits), over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_RRstar_conv` (b) (l.4770–4790)
and `Cl_rrm_conv_pt` (a) (l.4794–4806), along the ORIGINAL sequence. Target:
`NashRowOriginalRadiusSmallScaleUpperStatement'` (child B1 of
`NashRowOriginalRadiusSublevelCoverProof.lean`).

The interface between the two children is a quantity of the LIMIT alone: the parabolic
neighbourhood `P(z; s')` is unscathed in the regular part `ℛ` and carries `|Rm| ≤ s'⁻²`
(`RegularUnscathed`, `RegularCurvatureBound` at `o = none`, Definition 9.20 notation).

* `NashRowFrequentRadiusLimitCurvatureStatement'` (**B1-ii**, Hamilton compactness along a
  subsequence): a row sequence `X → z` with `r_Rm(X_k) > s` for infinitely many `k`, `s < θ`
  inside the time window, gives this limit bound at every `s' < s`.
* `NashRowLimitCurvatureRadiusFloorStatement'` (**B1-iii**, `ℛ ⊆ ℛ*` near `z` along subsequences
  plus the subsequence principle, under Assumption 15.6 at `Δ = 3`): the limit bound at `s'`
  gives `liminf r_Rm(X'_k) ≥ s'` for EVERY row sequence `X' → z`, along the original sequence.
* `nashRowOriginalRadiusSmallScaleUpper'_of_children` (proved): B1 from B1-ii and B1-iii.

The singular case (B1-i of the brief, `z ∉ ℛ`) needs no child: if `limsup r_Rm(X_k) > 0`, B1-ii
already puts `z` in `ℛ` (the first component of `RegularUnscathed`), and if it is `0` the
inequality is trivial.

## Non-circularity

Neither child mentions `NashRowStarCoverStatement'`, `lem1527RegularStar_of_starCover` or the
closers of boxes 2.16′/2.18; B1-iii's intended proof uses Theorem 15.28(b) and `Thm_NN_in_limit`
only along subsequences admitting `r̃` (B2 along those subsequences), as in
`noncollapsedRFLimitSubseqSmoothSubset_of_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

variable (E) in
/-- **Child B1-ii: frequent row curvature scale gives the limit curvature bound**
(`Cl_rrm_RRstar_conv` (b), l.4780–4790, first half). In the setting of
`NashRowOriginalRadiusSmallScaleUpperStatement'`, let `θ > 0` have its two-sided window
`[t(z) - θ², t(z) + θ²]` strictly inside the limit times, `X → z` within `C` (time-wise on `W`),
`0 < s < θ` and `r_Rm(X_k) > s` for infinitely many `k`. Then for every `0 < s' < s` the
parabolic neighbourhood `P(z; s')` of the limit is unscathed in `ℛ` and `|Rm| ≤ s'⁻²` on it.

*Why true.* Along the subsequence `κ` of those `k`, `|Rm| ≤ s⁻²` on `P(X_{κ i}; s)` in the rows;
the time window of these balls lies inside the limit times for large `i` (`s < θ`). With the
uniform Nash floor at the row points (`nashSupportRowUniformNashFloor`, Bamler I, Corollary 5.11)
and Shi's estimates, Hamilton compactness gives a smooth limit of the pointed balls along a
further subsequence; the `𝔽`-convergence within `C` identifies it with a neighbourhood of `z`
in `ℛ` (Bamler II, Theorem 9.31, as in `rowRadiusFloorSmooth'`), which therefore contains the
unscathed `P(z; s')` for `s' < s`, and the curvature bound passes to the limit. Estimated size:
150–250 lines over `rowRadiusFloorSmooth'`'s chart machinery. -/
def NashRowFrequentRadiusLimitCurvatureStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ (z : (P none).flow.SpaceTime) (θ : ℝ), 0 < θ →
    (∃ a ∈ (P none).times, a < (z.time : ℝ) - θ ^ 2) →
    (∃ b ∈ (P none).times, (z.time : ℝ) + θ ^ 2 < b) →
    ∀ X : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X o).time) (fun o => (extend z X o).point) W →
    ∀ s : ℝ, 0 < s → s < θ → (∃ᶠ k in atTop, ENNReal.ofReal s < (ρ k).radius (X k)) →
    ∀ s' : ℝ, 0 < s' → s' < s →
      RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' ∧
        RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' none z s'

variable (E) in
/-- **Child B1-iii: the limit curvature bound is a row curvature floor along the ORIGINAL
sequence** (`Cl_rrm_conv_pt` (a), l.4794–4806, with `ℛ ⊆ ℛ*` near `z`), under Assumption 15.6
at `Δ = 3`. In the setting of B1, if `θ > 0` has its two-sided window strictly inside the limit
times, `0 < s' < θ`, and `P(z; s')` is unscathed in `ℛ` with `|Rm| ≤ s'⁻²`, then
`liminf r_Rm(X'_k) ≥ s'` for every row sequence `X' → z` within `C` (time-wise on `W`).

*Why true.* Every point of `P(z; s')` lies in `ℛ`. For every subsequence `φ`, pass to `φ ∘ ψ`
admitting `r̃` (`Lem_tdrrm`); B2 along `φ ∘ ψ` and Theorem 15.28(b) give the null condition for
`𝒮*(φ ∘ ψ)`, so `Thm_NN_in_limit` along `φ ∘ ψ` and ε-regularity give `ℛ ∩ P(z; s') ⊆
ℛ*(φ ∘ ψ)` (the argument of `noncollapsedRFLimitSubseqSmoothSubset_of_children`, in the
general setting with `NashSupportRow'` rows). Smooth convergence on compact subsets of the
unscathed `P(z; s')` then captures `P(X'_{φψ i}; s'')` for `s'' < s'` (window inside the limit
times) with `|Rm| ≤ s''⁻²` for large `i`, i.e. `r_Rm(X'_{φψ i}) ≥ s''`; the subsequence principle
(`Filter.eventually_of_forall_strictMono_exists`) gives it along the whole sequence, and
`s'' ↑ s'` gives the `liminf` bound. Estimated size: 250–400 lines; split along
`ℛ ⊆ ℛ*(φψ)` and the capture step. -/
def NashRowLimitCurvatureRadiusFloorStatement' : Prop :=
  CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3 →
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ (z : (P none).flow.SpaceTime) (θ : ℝ), 0 < θ →
    (∃ a ∈ (P none).times, a < (z.time : ℝ) - θ ^ 2) →
    (∃ b ∈ (P none).times, (z.time : ℝ) + θ ^ 2 < b) →
    ∀ s' : ℝ, 0 < s' → s' < θ →
      RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
    ∀ X' : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X' o).time) (fun o => (extend z X' o).point) W →
      ENNReal.ofReal s' ≤ liminf (fun k => (ρ k).radius (X' k)) atTop

/-- **Child B1 over B1-ii and B1-iii.** For `X' → z` and `c < min(limsup r_Rm(X_k), θ)` pick
reals `c < s' < s < min(limsup r_Rm(X_k), θ)`; then `r_Rm(X_k) > s` frequently, B1-ii gives the
limit bound on `P(z; s')`, and B1-iii gives `liminf r_Rm(X'_k) ≥ s' > c`. -/
theorem nashRowOriginalRadiusSmallScaleUpper'_of_children
    (hii : NashRowFrequentRadiusLimitCurvatureStatement'.{u} E)
    (hiii : NashRowLimitCurvatureRadiusFloorStatement'.{u} E) :
    NashRowOriginalRadiusSmallScaleUpperStatement'.{u} E := by
  intro hcsr I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z θ hθ ha hb X hX
  have hlt : ∃ s ∈ (P none).times, (z.time : ℝ) < s := by
    obtain ⟨b, hb, hzb⟩ := hb
    exact ⟨b, hb, by nlinarith⟩
  unfold nashRowOriginalRadius
  split_ifs
  refine le_iInf₂ fun X' hX' => ?_
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨s, -, hcs, hsm⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨s', -, hcs', hs's⟩ := ENNReal.lt_iff_exists_real_btwn.1 hcs
  have hs'0 : 0 < s' := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hcs')
  have hs's' : s' < s := (ENNReal.ofReal_lt_ofReal_iff'.1 hs's).1
  have hs0 : 0 < s := hs'0.trans hs's'
  have hsθ : s < θ := (ENNReal.ofReal_lt_ofReal_iff'.1 (lt_of_lt_of_le hsm (min_le_right _ _))).1
  have hfreq : ∃ᶠ k in atTop, ENNReal.ofReal s < (ρ k).radius (X k) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) (lt_of_lt_of_le hsm (min_le_left _ _))
  obtain ⟨hun, hcurv⟩ :=
    hii P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z θ hθ ha hb X hX s hs0 hsθ hfreq s' hs'0 hs's'
  exact lt_of_lt_of_le hcs'
    (hiii hcsr P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z θ hθ ha hb s' hs'0 (hs's'.trans hsθ) hun hcurv
      X' hX')

end RicciFlow.Bamler.Structure
