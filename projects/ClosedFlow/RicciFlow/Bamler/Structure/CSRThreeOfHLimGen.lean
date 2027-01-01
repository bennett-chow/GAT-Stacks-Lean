/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171StagedThreeProved
import RicciFlow.Bamler.Structure.WorkingAssumptionTwoProved
import RicciFlow.Bamler.Structure.ConeLimitGenProved
import RicciFlow.Bamler.Structure.Prop161Proved
import RicciFlow.Bamler.Structure.Cor172Chain

/-! # Assumption 15.6 at `Δ = 3` in dimension `n`, over the centred entropy limit alone

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Prop_eps_reg_codim_4_weaker`
(Proposition 17.3, lines 6003–6009, proof lines 7150–7316) and the first steps of the
reduction proof of `Prop_reg_codim_4` (lines 6029–6043).

* `nSplitConeLinkChartsGen_proved`: the cone-link charts `NSplitConeLinkChartsStatementGen E n`
  in every dimension, with no hypotheses (`nSplitConeLinkCharts_of_coneLimitGen'` over the
  proved Theorem 15.80 at `(n - 2, 1, 2)`, the working assumption at `Δ = 2`, and the proved
  arc-length, sector-geometry, pullback and sector-test statements). The level-`2` §15
  premises of the staged form are not needed.
* `prop173StatementGen_of_hLimGen`: Proposition 17.3 in dimension `n` over
  `CentredSplitStaticEntropyLimitStatementGen E n` only.
* `canonicalSplittingRegularityThree_of_prop173Gen`: `CanonicalSplittingRegularity n 3` for
  `n ≥ 2` from Proposition 17.3 over `ℝⁿ`, through the proved steps 2–5 of
  `prop171OtherDimensionsStaged''_three_of_children` (deselfsimilar, all scales, the working
  assumption at `Δ = 3`, canonical frame).
* `canonicalSplittingRegularityThree_of_hLimGen`: `∀ n ≥ 2, n ≠ 4`, CSR`(n, 3)` from hLim-Gen;
  `canonicalSplittingRegularityThree_ne_four_of_hLimGen` adds `n ≤ 1`, and
  `canonicalSplittingRegularityThree_all_of_hLimGen` adds `n = 4` from a CSR`(4, 3)` premise.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

open RicciFlow.Analysis.Manifold

section General

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The cone-link charts of Proposition 17.3 in dimension `n`, proved.** The diagonal cone
limit is Theorem 15.80 at `(n - 2, 1, 2)` (`splitConeLimitStatementGen'_two_proved`); the
remaining inputs are the proved working assumption at `Δ = 2`, arc-length circle, sector
geometry, pullback metric transfer and sector tests. -/
theorem nSplitConeLinkChartsGen_proved (n : ℕ) : NSplitConeLinkChartsStatementGen.{u} E n :=
  nSplitConeLinkCharts_of_coneLimitGen' (splitConeLimitStatementGen'_two_proved n)
    workingAssumptionTwo arcLengthCircleStatement (nConeSectorGeometryGen_sector n)
    pullbackMetricTransfer
    (nConeSectorTestsGen_of_children n (nConeSectorMeasureGen_proved n)
      (nConeSectorTruncationGen_proved n))

/-- **Proposition 17.3 in dimension `n` over the centred entropy limit alone** (hLim-Gen).
`Prop_eps_reg_codim_2` is `epsRegCodimTwoDomain`; normalization, the slicing layer,
completeness and the entropy gap are proved; the cone-link charts are
`nSplitConeLinkChartsGen_proved`. -/
theorem prop173StatementGen_of_hLimGen {n : ℕ}
    (hLim : CentredSplitStaticEntropyLimitStatementGen.{u} E n) :
    Prop173StatementGen.{u} E n :=
  prop173StatementGen_of_coneChildren lowDimensionRadiusTop (splitInteriorPoleNormalizationGen n)
    (selectedFiberFloorReductionGen n epsRegCodimTwoDomain hLim)
    (nSplitConeLinkChartsGen_proved n) (nSplitConeLinkCompletenessGen n)
    (negativeEntropyGapGen n)

end General

/-- **Assumption 15.6 at `Δ = 3` over `ℝⁿ`, `n ≥ 2`, from Proposition 17.3 in dimension `n`.**
Steps 2–5 of `prop171OtherDimensionsStaged''_three_of_children`: remove selfsimilarity at
`k = n - 2`, pass from unit scale to every scale, the working assumption at `Δ = 3`
(with `Prop_eps_reg_codim_2` = `epsRegCodimTwoDomain`), then the canonical frame. -/
theorem canonicalSplittingRegularityThree_of_prop173Gen {n : ℕ} (hn : 2 ≤ n)
    (h173 : Prop173StatementGen.{u} (EuclideanSpace ℝ (Fin n)) n) :
    CanonicalSplittingRegularity.{u} n 3 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  have hUnit2 : ∀ A : ℝ, UnitSplitStaticRadiusBound.{u} (EuclideanSpace ℝ (Fin n))
      ((n - 2 : ℕ) : ℤ) A := fun A =>
    unitSplitStaticRadiusBound_of_selfsimilarGen (h173 hdim (A + 1))
  exact canonicalSplittingRegularity_of_workingAssumption n 3
    (workingAssumptionThree_of_allScalesGen hdim hn
      (splitStaticRadiusBoundAllScales_of_unit hUnit2) epsRegCodimTwoDomain)

/-- **Assumption 15.6 at `Δ = 3` over `ℝⁿ`, `n ≥ 2`, from hLim-Gen in dimension `n`.** -/
theorem canonicalSplittingRegularityThree_of_hLimGen_at {n : ℕ} (hn : 2 ≤ n)
    (hLim : CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n) :
    CanonicalSplittingRegularity.{u} n 3 :=
  canonicalSplittingRegularityThree_of_prop173Gen hn (prop173StatementGen_of_hLimGen hLim)

/-- **Assumption 15.6 at `Δ = 3` for every `n ≥ 2`, `n ≠ 4`, over hLim-Gen in those
dimensions.** -/
theorem canonicalSplittingRegularityThree_of_hLimGen
    (hLim : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n) :
    ∀ n : ℕ, 2 ≤ n → n ≠ 4 → CanonicalSplittingRegularity.{u} n 3 :=
  fun n hn h4 => canonicalSplittingRegularityThree_of_hLimGen_at hn (hLim n hn h4)

/-- **Assumption 15.6 at `Δ = 3` for `n ≤ 1`**: Proposition 17.1 there
(`prop171Gen_of_le_one`), Corollary 17.2 and monotonicity in `Δ`. -/
theorem canonicalSplittingRegularityThree_of_le_one {n : ℕ} (hn : n ≤ 1) :
    CanonicalSplittingRegularity.{u} n 3 :=
  (cor172Gen_of_prop171Gen (prop171Gen_of_le_one hn)).mono_delta (by norm_num)

/-- **Assumption 15.6 at `Δ = 3` for every `n ≠ 4`, over hLim-Gen for `n ≥ 2`, `n ≠ 4`.** -/
theorem canonicalSplittingRegularityThree_ne_four_of_hLimGen
    (hLim : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n) :
    ∀ n : ℕ, n ≠ 4 → CanonicalSplittingRegularity.{u} n 3 := fun n h4 => by
  by_cases hn : 2 ≤ n
  · exact canonicalSplittingRegularityThree_of_hLimGen hLim n hn h4
  · exact canonicalSplittingRegularityThree_of_le_one (by omega)

/-- **Assumption 15.6 at `Δ = 3` in every dimension**, over hLim-Gen for `n ≥ 2`, `n ≠ 4`,
and CSR`(4, 3)` (e.g. `canonicalSplittingRegularity_four_three_of_twoLeaves`). This is the
form of the `hcsr` binder of the `_of_csrThree` box closers. -/
theorem canonicalSplittingRegularityThree_all_of_hLimGen
    (hLim : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (h4 : CanonicalSplittingRegularity.{u} 4 3) :
    ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3 := fun n _ => by
  by_cases hn : n = 4
  · subst hn; exact h4
  · exact canonicalSplittingRegularityThree_ne_four_of_hLimGen hLim n hn

end RicciFlow.Bamler.Structure
