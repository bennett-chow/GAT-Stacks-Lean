/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashNullAe
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseqStarCoverUnif
import RicciFlow.Bamler.Structure.SpineOverThreeLeaves
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain

/-! # Theorem 15.28(a) for `𝒮*` of the given sequence, primed rows, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_SS_dimension_bound_limit` (a)
(l.4988–4995) with `Prop_cover_sublevel_tdrrm` (l.4931–4945), in the general setting of
`NashRowStarCoverStatement'` (`NashNullAe.lean`; Bamler II, Section 9.4, `NashSupportRow'` rows of
bounded pole times).

The route avoids the subsequence of `Lem_tdrrm` (whose `r̃` vanishes only on `𝒮*(ψ) ⊆ 𝒮*`, the
wrong direction) through the ORIGINAL-sequence curvature scale

  `r_*(z) = inf over row sequences X → z within C (time-wise on W) of liminf r_Rm(X_k)`

(`nashRowOriginalRadius`; set to `0` at points not below a later limit time, where the target
asks for nothing).

* `NashRowLiminfRadiusSmoothStatement' E` (**child A**, `Cl_rrm_RRstar_conv` (a),
  l.4772–4779, along the given sequence): a row sequence converging to `z` with positive
  `liminf r_Rm` makes `z` a point of smooth convergence.
* `NashRowOriginalRadiusSublevelCoverStatement' E` (**child B**, Proposition 15.26 for `r_*`
  under Assumption 15.6 at `3 ≤ Δ ≤ n + 2`): the sublevel cover `RadiusSublevelSliceCoverAt`
  of `r_*` at every limit time below a later limit time.
* `nashRowOriginalRadius_eq_zero_of_not_mem_smoothSet` (proved): `𝒮* ⊆ {r_* = 0}`, from
  child A and the existence of converging row sequences
  (`Setting.exists_pointConvergesWithin_extend`, journal Theorem 6.19).
* `nashRowStarCover'_of_children` (proved): `NashRowStarCoverStatement' E` over
  `CanonicalSplittingRegularity (dim E) 3` and the two children, by the re-centring
  `setSliceCoverAt_of_radiusSublevelCover` with `η = 1/2 < Δ - 2 = 1`.
* `nashRowStarCover'_of_csrFour`, `nashRowStarCover'_of_spineLeaves` and the Euclidean family
  form `nashRowStarCover'_euclidean_of_spineLeaves` (the binder `hstar` of
  `thm1560Worldline_four_of_leaves`).

## Circularity verdict (J97)

No circularity. The old warning (`LimitRowWindowNullAe.lean`, l.15–18) is that slice covers at
`Δ ≥ 2` need Assumption 15.6 at `Δ ≥ 2`, whose source proof passes through `ℛ ⊆ ℛ*`. Here:

* Assumption 15.6 enters only as the binder `CanonicalSplittingRegularity (dim E) 3`; its
  producer `canonicalSplittingRegularityThree_of_spineLeaves` has the binders `hA`, `hC`,
  `hDevWA` only (no `ℛ ⊆ ℛ*`, no null condition, no `NashRowStarCoverStatement'`); and on
  limit rows `ℛ ⊆ ℛ*` is proved hypothesis-free through the `Δ = 1` route (`limitRowRegularStar`,
  `limitRowWindowRadiusTransfer`).
* Child A is a statement about curvature bounds along one converging sequence (Hamilton
  compactness and uniqueness of the `𝔽`-limit, Bamler II, Theorem 9.31); it uses neither
  `ℛ ⊆ ℛ*` nor any null condition.
* Child B uses Assumption 15.6 at row points, the `𝔽`-convergence of the whole sequence and the
  quantitative strata of the LIMIT (Propositions 15.24, 15.25, Bamler I basic covering); it uses
  neither `ℛ ⊆ ℛ*`, nor `ℛ = ℛ*`, nor the null condition `NashSmallScaleNullAeStatement'` that
  consumes the target.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal

attribute [local instance] Classical.propDecidable

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **The original-sequence curvature scale `r_*`** (the radius of the docstring of
`NoncollapsedRFLimitStarCoverStatement`, in the general setting): at a limit point `z` strictly
below some limit time, the infimum over all row sequences `X → z` within `C` (time-wise on `W`;
Bamler II, Definition 6.10) of `liminf r_Rm(X_k)`; `0` at the other points. No subsequence is
taken. -/
def nashRowOriginalRadius {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) {τ₀ Y₀ : ℝ}
    (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    (z : (P none).flow.SpaceTime) : ℝ≥0∞ :=
  if ∃ s ∈ (P none).times, (z.time : ℝ) < s then
    ⨅ (X : ∀ k, (P (some k)).flow.SpaceTime)
      (_ : C.PointConvergesWithin (fun o => (extend z X o).time)
        (fun o => (extend z X o).point) W),
      liminf (fun k => (ρ k).radius (X k)) atTop
  else 0

variable (E) in
/-- **Child A: positive curvature scale along one converging sequence gives smooth convergence**
(Bamler III `Cl_rrm_RRstar_conv` (a), l.4772–4779, along the GIVEN sequence; Bamler II,
Theorem 9.31). In the setting of `NashRowStarCoverStatement'`, if a row sequence `X` converges to
a limit point `z` strictly below some limit time within `C` (time-wise on `W`) and
`liminf r_Rm(X_k) > 0`, then `z ∈ ℛ* = smoothSet C W`.

*Why true.* If `liminf r_Rm(X_k) > 2r > 0`, then `|Rm| ≤ r^{-2}` on `P(X_k; r)` for large `k`;
with the noncollapsing at `X_k` (pole bound `𝒩_{p_k}(τ₀) ≥ -Y₀`, bounded pole times, Bamler I,
Corollary 5.11) and Shi's estimates, Hamilton compactness gives smooth subsequential limits of
the pointed parabolic balls, and the `𝔽`-convergence within `C` identifies every such limit with
a neighbourhood of `z` in the regular part of the limit (Bamler II, Theorem 9.31). Since the
limit is unique, the whole sequence converges smoothly there (Definition 9.20), so `z ∈ ℛ*`. The
special case `W = ∅`, whole rows with one common top, `E = ℝⁿ` is
`isSmoothAt_of_original_compactConvergence_curvatureRadius_liminf_pos`
(`OriginalCurvatureRadiusLimits.lean`). -/
def NashRowLiminfRadiusSmoothStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ z : (P none).flow.SpaceTime, (∃ s ∈ (P none).times, (z.time : ℝ) < s) →
    ∀ X : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X o).time) (fun o => (extend z X o).point) W →
      0 < liminf (fun k => (ρ k).radius (X k)) atTop →
      z ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'

variable (E) in
/-- **Child B: Proposition 15.26 for the original-sequence scale `r_*`**
(`Prop_cover_sublevel_tdrrm`, l.4931–4945, with `Prop_prelim_quanti_strat_XX`, l.4909–4925),
under Assumption 15.6 at `3 ≤ Δ ≤ n + 2`, `n = dim E`. In the setting of
`NashRowStarCoverStatement'`, at every limit time `t` below a later limit time `t'`, `r_*` has
the sublevel cover `RadiusSublevelSliceCoverAt` at `t` with exponent `Δ`.

*Why true.* Pieces `U A = P*(x'; A, -T) ∩ 𝒳_{<t'}`, `A ∈ ℕ`, with `x'` at the time `t'` and
`-T ∈ (a, t)` a limit time (left-open times); they exhaust `𝒳_t` (finite `W₁` distances) and lie
above `-T = a + σ`, and contain no point of the top slice (where `r_* = 0` by definition). Fix
`η > 0` and `ε = min(η, ε̄)`. A point `z ∈ U A` outside the quantitative stratum
`S̃^{ε, n+2-Δ}_{σ', ε}` (Proposition 15.24, intrinsic to the limit) is strongly split at a scale
`≥ σ'`; by the `𝔽`-convergence of the WHOLE sequence, for every `X → z` within `C` the row
neighbourhoods `P*(X_k; ·)` are strongly split for large `k`, so Assumption 15.6 with the
noncollapsing at `X_k` (pole bound, bounded pole times) and Proposition 15.12 give
`r_Rm(X_k) ≥ c σ'`, i.e. `r_*(z) ≥ c σ'`. Hence `{r_* ≤ r} ∩ U A ⊆ S̃^{ε, n+2-Δ}_{c⁻¹r, ε}`,
covered by `C r^{-n-2+Δ-ε}` sets `P*(·; r/2)` (Proposition 15.25(b), Bamler I basic covering),
re-centred on `{r_* ≤ r} ∩ U A` at radius `r`. This is the argument of
`CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover` with the
liminf radius in place of a limit radius. -/
def NashRowOriginalRadiusSublevelCoverStatement' : Prop :=
  ∀ Δ : ℕ, CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) Δ → 3 ≤ Δ →
    Δ ≤ Module.finrank ℝ E + 2 →
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) → (∀ o, (P o).times.Nontrivial) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ t : (P none).times, (∃ t' ∈ (P none).times, (t : ℝ) < t') →
      RadiusSublevelSliceCoverAt (P none).flow (nashRowOriginalRadius C W ρ)
        (Module.finrank ℝ E) Δ t

/-- **`𝒮* ⊆ {r_* = 0}`** over child A. Below a later limit time some row sequence converges to
`z` (`Setting.exists_pointConvergesWithin_extend`); if `z ∉ ℛ*`, child A forces
`liminf r_Rm = 0` along it, so the infimum vanishes. At the other points `r_* = 0` by
definition. -/
theorem nashRowOriginalRadius_eq_zero_of_not_mem_smoothSet
    (hA : NashRowLiminfRadiusSmoothStatement'.{u} E) {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀) (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T) (z : (P none).flow.SpaceTime)
    (hz : z ∉ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible') :
    nashRowOriginalRadius C W ρ z = 0 := by
  unfold nashRowOriginalRadius
  split_ifs with hlt
  · have hne : ∀ k, Nonempty (P (some k)).flow.SpaceTime := fun k => by
      obtain ⟨s, hs⟩ := (hIn (some k)).nonempty
      obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure
        ((P (some k)).conjugate.probability ⟨s, hs⟩ : Measure ((P (some k)).flow.Slice ⟨s, hs⟩))
      exact ⟨⟨⟨s, hs⟩, y⟩⟩
    obtain ⟨X, hX⟩ := hS.exists_pointConvergesWithin_extend z fun k => Classical.choice (hne k)
    refine le_antisymm ((iInf₂_le X hX).trans ?_) zero_le
    exact not_lt.1 fun hpos => hz (hA P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z hlt X hX hpos)
  · rfl

/-- **Theorem 15.28(a) for `𝒮*` of the given sequence, primed rows** (`NashRowStarCoverStatement'`),
over Assumption 15.6 at `Δ = 3` in dimension `dim E` and the two children: the sublevel cover of
`r_*` (child B at `Δ = 3`, `3 ≤ n + 2`) re-centred on `𝒮* ⊆ {r_* = 0}` with `η = 1/2`. -/
theorem nashRowStarCover'_of_children
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 3)
    (hA : NashRowLiminfRadiusSmoothStatement'.{u} E)
    (hB : NashRowOriginalRadiusSublevelCoverStatement'.{u} E) :
    NashRowStarCoverStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop t ht
  have hn : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  exact setSliceCoverAt_of_radiusSublevelCover (P none).flow (hS.ordConnected_times none) _
    (nashRowOriginalRadius C W ρ)
    (fun z hz => nashRowOriginalRadius_eq_zero_of_not_mem_smoothSet hA hS hIn hτ₀ ρ hTop z hz) t
    (η := 1 / 2) (by norm_num) (by norm_num)
    (hB 3 hcsr le_rfl (by omega) P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop t ht)

/-- **The same over Assumption 15.6 at `Δ = 4`** (`Cor_working_ass_holds`, l.5997), through
monotonicity in `Δ`. -/
theorem nashRowStarCover'_of_csrFour
    (hcsr : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) 4)
    (hA : NashRowLiminfRadiusSmoothStatement'.{u} E)
    (hB : NashRowOriginalRadiusSublevelCoverStatement'.{u} E) :
    NashRowStarCoverStatement'.{u} E :=
  nashRowStarCover'_of_children (hcsr.mono_delta (by norm_num)) hA hB

/-- **The same over the three general-`n` spine leaves**
(`canonicalSplittingRegularityThree_of_spineLeaves`), which boxes 2.16′ and 2.18 already bind. -/
theorem nashRowStarCover'_of_spineLeaves
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hsmooth : NashRowLiminfRadiusSmoothStatement'.{u} E)
    (hcover : NashRowOriginalRadiusSublevelCoverStatement'.{u} E) :
    NashRowStarCoverStatement'.{u} E :=
  nashRowStarCover'_of_children
    (canonicalSplittingRegularityThree_of_spineLeaves hA hC hDevWA (Module.finrank ℝ E))
    hsmooth hcover

/-- **The binder `hstar` of `thm1560Worldline_four_of_leaves`** (`E = ℝⁿ`, every `n`) over the
spine leaves and the two children in every dimension. -/
theorem nashRowStarCover'_euclidean_of_spineLeaves
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hsmooth : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowLiminfRadiusSmoothStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hcover : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowOriginalRadiusSublevelCoverStatement'.{0} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)) :=
  fun n _ => nashRowStarCover'_of_spineLeaves hA hC hDevWA (hsmooth n) (hcover n)

end RicciFlow.Bamler.Structure
