/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowLiminfRadiusSmoothProof

/-! # Proposition 15.26 for the original-sequence scale `r_*`, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Prop_cover_sublevel_tdrrm` (l.4931–4945)
with `Prop_prelim_quanti_strat_XX` (l.4909–4925), `Lem_tdrrm` (l.4741–4761) and its Claims
`Cl_rrm_RRstar_conv`, `Cl_rrm_conv_pt` (l.4764–4810). Target:
`NashRowOriginalRadiusSublevelCoverStatement'` (child B of `NashRowStarCoverPrimeProof.lean`).

## Why the J97 sketch does not close child B by itself

The sequence strata of Proposition 15.24(a) (l.4911–4917; `strongQuantitativeLimitStratum` in the
repository) are defined by an *infinitely many `i`* condition: `x ∉ 𝒮̃` iff SOME sequence
`xᵢ → x` is FREQUENTLY selfsimilar and strongly split at a scale in `(σ, ε)`. With Assumption 15.6
this gives only `limsup r_Rm(xᵢ) ≥ c σ` along that one sequence. The printed proof (l.4939–4943)
concludes `r̃(x) = lim r_Rm(xᵢ) ≥ c σ` because `r̃` is a TRUE limit along every sequence
(`Lem_tdrrm` (a), after passing to a subsequence). The scale
`r_* = inf_{xᵢ → x} liminf r_Rm(xᵢ)` is not a limit along the original sequence, so a lower bound
for one `limsup` does not bound `r_*` from below. The step "for every `X → z` the row points are
strongly split for large `k`" of the J97 docstring would need an intrinsic transfer of strong
splitting from one sequence to all, which Proposition 15.24 does not give.

The original-sequence limit itself is FALSE in this generality: take flat tori on
`D_k = [-1, 0]` for even `k`, and for odd `k` on `D_k = [-2, 0]` flows that are flat up to `o(1)` on
`[-1, 0]` but carry a curvature bump of size `ℓ_k^{-2}` at time `-3/2` (scale `ℓ_k → 0`), all
restricted to `(-1, 0]`. Both subsequences `𝔽`-converge to the flat torus on `(-1, 0]`; at a limit
point of time `-1 + δ` the two-sided row radii are `∞` for even `k` and at most
`max(√(1/2 + δ), diam)` for odd `k`. So `r_Rm` has no limit along the sequence, although the
sublevel cover holds trivially there. The two children below therefore use only `limsup`, and only
at scales `θ` whose two-sided time window lies inside the limit times.

## The children

* `NashRowRadiusSublevelCoverOfUpperStatement'` (**B2**, the printed argument): Proposition 15.26
  for EVERY `R` with `min(limsup r_Rm(xᵢ), θ) ≤ R(x)` (predicate `NashRowRadiusSmallScaleUpper`).
* `NashRowOriginalRadiusSmallScaleUpperStatement'` (**B1**, the subsequence-independence):
  `r_*` satisfies that predicate.
* `nashRowOriginalRadiusSublevelCover'_of_children` (proved): child B from B1 and B2.
* `nashRowStarCover'_euclidean_of_spineLeaves_upper` (proved): the binder `hstar` of
  `thm1560Worldline_four_of_leaves` over the spine leaves, B1 and B2 (child A is proved, J108).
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

/-- **`R` bounds the small-scale upper limits of the row curvature scales.** For every limit
point `z`, every `θ > 0` whose two-sided window `[t(z) - θ², t(z) + θ²]` lies strictly between two
limit times, and every row sequence `X → z` within `C` (time-wise on `W`),
`min(limsup r_Rm(X_k), θ) ≤ R z`. This is the only property of `r̃` used in the proof of
`Prop_cover_sublevel_tdrrm` (l.4939–4943: `r̃(x') ≥ limsup c r'_i`). -/
def NashRowRadiusSmallScaleUpper {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {A : Set ℝ} (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    {τ₀ Y₀ : ℝ} (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    (R : (P none).flow.SpaceTime → ℝ≥0∞) : Prop :=
  ∀ (z : (P none).flow.SpaceTime) (θ : ℝ), 0 < θ →
    (∃ a ∈ (P none).times, a < (z.time : ℝ) - θ ^ 2) →
    (∃ b ∈ (P none).times, (z.time : ℝ) + θ ^ 2 < b) →
    ∀ X : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X o).time) (fun o => (extend z X o).point) W →
      min (limsup (fun k => (ρ k).radius (X k)) atTop) (ENNReal.ofReal θ) ≤ R z

variable (E) in
/-- **Child B2: Proposition 15.26 for every small-scale upper bound `R`**
(`Prop_cover_sublevel_tdrrm`, l.4931–4945, with `Prop_prelim_quanti_strat_XX`, l.4909–4925),
under Assumption 15.6 at `3 ≤ Δ ≤ n + 2`, `n = dim E`, in the setting of
`NashRowStarCoverStatement'`.

*Why true (the printed argument).* Pieces `U A = P*(x'; A, -T) ∩ 𝒳_{≤ t''}` with `x'` at a limit
time `t' > t`, `t < t'' < t'`, and `-T = a + σ` above a limit time `a` (left-open times); they
exhaust `𝒳_t`. For `z ∈ U A` the window condition of `NashRowRadiusSmallScaleUpper` holds with
`θ = min(√σ, √(t' - t''))/2`. Fix `η`, `ε = min(η, ε̄)`, `σ' = c⁻¹ r`, `r ≤ r₀ < θ`. If `z ∈ U A`
is off the sequence stratum `𝒮̃^{ε, n+2-Δ}_{σ', ε}` (Prop 15.24(a)), some `X → z` is frequently
selfsimilar and strongly split at scales `r'_k ∈ (σ', ε)`; Assumption 15.6 with the uniform Nash
floor at the row points (`nashSupportRowUniformNashFloor`) and Prop 15.12 give
`r_Rm(X_k) ≥ c σ' = r` frequently, hence `R z ≥ min(limsup r_Rm(X_k), θ) ≥ r`, contradicting
`R z ≤ r` up to the factor 2 absorbed in `c`. So `{R ≤ r} ∩ U A ⊆ 𝒮̃`, covered by
`C r^{-n-2+Δ-ε}` sets `P*(·; r)` centred in `{R ≤ r} ∩ U A` (Prop 15.24(b): row covers, Bamler I
basic covering, `Lem_pass_covering_limit`). Template: the common-top, `W = ∅` case
`CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover`
(`exists_continuous_selectedRadius_stratum_scale` and
`exists_finset_refined_strongQuantitativeLimitStratum_subset_cover`), which use the Tendsto
hypothesis only through this upper bound. -/
def NashRowRadiusSublevelCoverOfUpperStatement' : Prop :=
  ∀ Δ : ℕ, CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) Δ → 3 ≤ Δ →
    Δ ≤ Module.finrank ℝ E + 2 →
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) → (∀ o, (P o).times.Nontrivial) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ R : (P none).flow.SpaceTime → ℝ≥0∞, NashRowRadiusSmallScaleUpper C W ρ R →
    ∀ t : (P none).times, (∃ t' ∈ (P none).times, (t : ℝ) < t') →
      RadiusSublevelSliceCoverAt (P none).flow R (Module.finrank ℝ E) Δ t

variable (E) in
/-- **Child B1: `r_*` bounds the small-scale upper limits** (`Cl_rrm_RRstar_conv` (b),
l.4770–4790, and `Cl_rrm_conv_pt` (a), l.4794–4806, along the ORIGINAL sequence), under
Assumption 15.6 at `Δ = 3`: for `X, X' → z` within `C` and `θ` as in
`NashRowRadiusSmallScaleUpper`, `min(limsup r_Rm(X_k), θ) ≤ liminf r_Rm(X'_k)`.

*Why true.* If `z ∉ ℛ`, every subsequence with positive `liminf r_Rm` would put `z` in
`ℛ*(κ) ⊆ ℛ` (child A along `κ`, `nashRowLiminfRadiusSmooth'`), so `r_Rm(X_k) → 0` along every
sequence and the left side is `0`. If `s < min(limsup r_Rm(X_k), θ)`, then along a subsequence
`κ` the rows have `|Rm| ≤ s⁻²` on `P(X_k; s)` (window inside the limit times by the choice of
`θ`), and Hamilton compactness with the Nash floor puts `P(z; s)` in `ℛ*(κ)` with `|Rm| ≤ s⁻²`.
With `ℛ*(κ) ⊆ ℛ*` (the original-sequence form of `NoncollapsedRFLimitSubseqSmoothSubsetStatement`:
Theorem 15.28(b) and `Thm_NN_in_limit` along radius subsequences, which use B2 along
subsequences and NOT `NashRowStarCoverStatement'`), the original sequence converges smoothly on
compact subsets of `P(z; s)`, so `r_Rm(X'_k) ≥ s'` eventually for every `s' < s` and every
`X' → z`. The time-window restriction is necessary: see the module docstring. -/
def NashRowOriginalRadiusSmallScaleUpperStatement' : Prop :=
  CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3 →
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) → (∀ o, (P o).times.Nontrivial) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    NashRowRadiusSmallScaleUpper C W ρ (nashRowOriginalRadius C W ρ)

/-- **Child B (`NashRowOriginalRadiusSublevelCoverStatement'`) over B1 and B2**: B2 applied to
`R = r_*`, whose hypothesis is B1 at `Δ = 3` (monotonicity in `Δ`). -/
theorem nashRowOriginalRadiusSublevelCover'_of_children
    (hB1 : NashRowOriginalRadiusSmallScaleUpperStatement'.{u} E)
    (hB2 : NashRowRadiusSublevelCoverOfUpperStatement'.{u} E) :
    NashRowOriginalRadiusSublevelCoverStatement'.{u} E := by
  intro Δ hcsr h3 hΔ I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop t ht
  exact hB2 Δ hcsr h3 hΔ P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop _
    (hB1 (hcsr.mono_delta h3) P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop) t ht

/-- **The binder `hstar` of `thm1560Worldline_four_of_leaves`** (`E = ℝⁿ`, every `n`) over the
three spine leaves and the children B1, B2 in every dimension; child A is
`nashRowLiminfRadiusSmooth'` (J108). -/
theorem nashRowStarCover'_euclidean_of_spineLeaves_upper
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hB1 : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowOriginalRadiusSmallScaleUpperStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hB2 : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowRadiusSublevelCoverOfUpperStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)) :=
  nashRowStarCover'_euclidean_of_spineLeaves hA hC hDevWA
    (fun _ _ => nashRowLiminfRadiusSmooth')
    (fun n _ => nashRowOriginalRadiusSublevelCover'_of_children (hB1 n) (hB2 n))

end RicciFlow.Bamler.Structure
