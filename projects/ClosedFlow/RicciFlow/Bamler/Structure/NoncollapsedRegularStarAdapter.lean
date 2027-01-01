/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedFLimitPresentation
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport

/-! # D01's Theorem 2.5 child: the two inclusions

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.5 (`Thm_R_RR_star_intro`,
l.534), proved as Corollary `Cor_RRstar_RR` (l.5264) from Theorem `Thm_NN_in_limit` (l.5245)
and Theorem `Thm_SS_dimension_bound_limit` (l.4988). Bamler II (journal numbering) Theorem 9.21
and Lemma 9.23 for `R* ⊆ R`.

`NoncollapsedRegularStarStatement E` (child 3 of D01) is split into its two inclusions below
the final time:

* `R* ⊆ R` is **proved** here (`regularStar_subset_regularPart`) from the export
  `lemma923_chart_uniform_bounded` (Bamler II, Lemma 9.23 / Theorem 9.21, domain clause),
  applied to the standing `Setting` of the limit. It needs no noncollapsing.
* `R ⊆ R*` is the one remaining child, `NoncollapsedRegularSubsetStarStatement E`, the content
  of Bamler III, Section 15.

`noncollapsedRegularStar_of_subset` closes child 3 over the second one.

## Comparison with Lane B

The three committed statements `LimitRowSmoothConvergenceAlongStatement`,
`LimitRowSliceAlongStatement` and `LimitRowSpacetimeConvergenceAlongStatement` all take
membership in `smoothSet` as a **hypothesis** of every clause and conclude smooth convergence
there (Theorem 9.21 in the forward direction). None of them concludes membership in
`smoothSet`, so none of them implies `R ⊆ R*`; they are consumers of Theorem 2.5, not parents.
The limit-row form of `R ⊆ R*` is `LimitRowRegularStarStatement` (`RegularPartSliceEngine`), and
it covers only `T_∞ = ∞` (the rows of `LimitRow` exist back to `T - ε_i⁻¹`, `ε_i → 0`),
whereas `NoncollapsedFLimit` allows `T_∞ < ∞`. So child 3 is the generalization; see
the project notes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **`R* ⊆ R` below the final time** (Bamler II, Theorem 9.21, domain clause, via Lemma 9.23:
`lemma923_chart_uniform_bounded`). Every point of smooth convergence of an `𝔽`-limit at a time
below `T` is a regular point of the limit. No noncollapsing is used. -/
theorem NoncollapsedFLimit.regularStar_subset_regularPart {S : ClosedPointedRicciSequence.{u} E}
    (L : NoncollapsedFLimit S) :
    L.regularStar ∩ {z | (z.time : ℝ) < S.time} ⊆
      L.limit.flow.regularPart ∩ {z | (z.time : ℝ) < S.time} := by
  rintro z ⟨hz, hlt⟩
  exact ⟨(lemma923_chart_uniform_bounded L.setting L.ordConnected L.nontrivial L.compatible z hz
    ⟨S.time, L.times_greatest.1, hlt⟩).1, hlt⟩

/-- **The remaining child: `R ⊆ R*` below the final time** (Bamler III, Corollary
`Cor_RRstar_RR`, l.5264; Theorem 2.5, l.534). Under the noncollapsing bound, every regular point
of an `𝔽`-limit of the rows at a time below `T` is a point of smooth convergence of the given
sequence (Bamler II, Definition 9.20).

*Why true (the source route).* Let `x ∈ R` with `t(x) < T`. By `Thm_NN_in_limit`(c),
`𝒩_x(r²) → 0` as `r ↘ 0` along scales with `ν_{x; t(x) - r²}(S*_{t(x) - r²}) = 0`, and by
`Thm_SS_dimension_bound_limit`(b) (from `Prop_cover_sublevel_tdrrm` and `Lem_nu_Pstar_bound`)
this condition holds for almost every `r`; pick such an `r` with `𝒩_x(r²) ≥ -ε₀` and
`[t(x) - r², t(x)] ⊆ I_∞`. Then `Thm_NN_in_limit`(b) (ε-regularity in the limit, from the
convergence of the pointed Nash entropy, (a), and the row ε-regularity of Bamler I) gives
`x ∈ R*` for the subsequence defining `r̃_Rm` (`Lem_tdrrm`); `Cor_RRstar_RR` removes the
subsequence: every subsequence has a further one along which `x` is smooth, and the witness of
Definition 9.20 is a curvature-radius floor at points converging to `x`, which by the row
ε-regularity holds along the whole sequence. Noncollapsing is what makes the limit
`H_n`-concentrated with the Nash entropy bounded below (Bamler III, l.4476–4493); without it,
Theorem 2.5 fails (collapsed limits). Uses neither Proposition 17.1 nor the hypothesis `h17`. -/
def NoncollapsedRegularSubsetStarStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (S : ClosedPointedRicciSequence.{u} E) (τ₀ Y₀ : ℝ), S.IsNoncollapsed τ₀ Y₀ →
    ∀ L : NoncollapsedFLimit S,
      L.limit.flow.regularPart ∩ {z | (z.time : ℝ) < S.time} ⊆ L.regularStar

/-- **D01's Theorem 2.5 child closed over `R ⊆ R*`**: the inclusion `R* ⊆ R` is
`NoncollapsedFLimit.regularStar_subset_regularPart`. -/
theorem noncollapsedRegularStar_of_subset
    (hsub : NoncollapsedRegularSubsetStarStatement.{u} E) :
    NoncollapsedRegularStarStatement.{u} E := by
  intro S τ₀ Y₀ hnc L
  refine (L.regularStar_subset_regularPart).antisymm fun z hz => ⟨?_, hz.2⟩
  exact hsub S τ₀ Y₀ hnc L hz

/-- Conversely, child 3 gives `R ⊆ R*` below the final time: the two statements are
equivalent. -/
theorem noncollapsedRegularSubsetStar_of_regularStar
    (h : NoncollapsedRegularStarStatement.{u} E) :
    NoncollapsedRegularSubsetStarStatement.{u} E := by
  intro S τ₀ Y₀ hnc L z hz
  rw [← h S τ₀ Y₀ hnc L] at hz
  exact hz.1

end RicciFlow.Bamler.Structure
