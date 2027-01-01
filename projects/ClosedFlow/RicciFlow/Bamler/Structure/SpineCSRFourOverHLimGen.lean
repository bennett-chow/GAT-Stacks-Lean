/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CSRThreeOfHLimGen
import RicciFlow.Bamler.Structure.Prop171StaticConeStepThreeClosure
import RicciFlow.Bamler.Structure.OrientedRegularShiftedRowThreeProof
import RicciFlow.Bamler.Structure.ScaledOrientedRowThreeProof
import RicciFlow.Bamler.Structure.ConeLinkThreeGaussianAreaProof
import RicciFlow.Bamler.Structure.Prop171StepThreeAssemblyProof

/-! # The general-`n` spine: Proposition 17.1 and CSR`(n, 4)` over hLim-Gen

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the reduction proof of `Prop_reg_codim_4`
(Proposition 17.1, lines 6012–6043) on top of `Prop_eps_reg_codim_4_weaker` (Proposition 17.3,
lines 6003–6009, proof lines 7150–7316), and Corollary 17.2.

* `prop171StaticConeStepThree_proved`: the frozen `Prop171StaticConeStepThreeStatement` (hStep),
  from its four proved leaves.
* `unitSplitStaticRadiusBound_three_of_workingAssumption`: the primed sibling of hStep. Its proof
  (`prop171StaticConeStepThree_of_children`) reads only the working assumption at `Δ = 3` and the
  diagonal Theorem 15.80 premise `(n - 3, 2, 3)`, which is proved
  (`splitConeLimitStatementGen'_three_proved`). So the unit static bound at `k = n - 3` holds for
  every `n ≥ 2` (including `n = 4`) from the working assumption at `Δ = 3` alone, with no
  Theorem 15.28/15.50/15.60/15.69 premise at `Δ = 3`.
* `prop171Gen_of_hLimGen_at`: Proposition 17.1 in dimension `n ≥ 2` over hLim-Gen at `n` alone
  (Proposition 17.3 by `prop173StatementGen_of_hLimGen`, deselfsimilar, all scales, the working
  assumption at `Δ = 3`, the primed hStep, canonical frame).
* `prop171OtherDimensions_of_hLimGen`: the frozen `Prop171OtherDimensionsStatement` (hOther) over
  hLim-Gen for `n ≥ 2`, `n ≠ 4`. None of the thirteen per-`n` premises of
  `prop171OtherDimensions_of_staged''` remains: the level-`2` and level-`3` Theorem
  15.50/15.60/15.69 binders are not consumed on this route.
* `canonicalSplittingRegularityFour_of_hLimGen_and_four`:
  `CanonicalSplittingRegularityFourStatement` (the `hcsr` binder of the Box 2.16/2.18/2.18e
  closers) over hLim-Gen for `n ≥ 2`, `n ≠ 4`, and Proposition 17.1 at `n = 4`;
  `canonicalSplittingRegularityFour_of_hLimGen` takes hLim-Gen at `n = 4` instead of
  Proposition 17.1 there.
-/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- **hStep, proved.** `Prop171StaticConeStepThreeStatement` from its four leaves:
`orientedRegularShiftedRowThree`, `scaledOrientedRowThree`, `coneLinkThreeGaussianArea` and
`prop171StepThreeAssembly`. -/
theorem prop171StaticConeStepThree_proved : Prop171StaticConeStepThreeStatement.{u} :=
  prop171StaticConeStepThree_of_leaves orientedRegularShiftedRowThree scaledOrientedRowThree
    coneLinkThreeGaussianArea prop171StepThreeAssembly

/-- **Primed hStep: the `Δ = 3` cone contradiction from the working assumption at `Δ = 3`
alone**, in every dimension `n ≥ 2`. For `n = 2` there is no split coordinate
(`unitSplitStaticRadiusBound_two_of_workingAssumption`); for `n ≥ 3` the assembly
`prop171StepThreeAssembly` over the proved oriented rows and area bound, with the proved diagonal
Theorem 15.80 premise `(n - 3, 2, 3)`, and the selfsimilarity removal at `k = n - 3`. -/
theorem unitSplitStaticRadiusBound_three_of_workingAssumption {n : ℕ} (hn : 2 ≤ n)
    (hW3 : WorkingAssumptionStatement.{u} (EuclideanSpace ℝ (Fin n)) 3) (A : ℝ) :
    UnitSplitStaticRadiusBound.{u} (EuclideanSpace ℝ (Fin n)) ((n : ℤ) - 3) A := by
  rcases Nat.lt_or_ge n 3 with hlt | h3
  · obtain rfl : n = 2 := by omega
    exact unitSplitStaticRadiusBound_two_of_workingAssumption hW3 A
  · have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    have hk : (((n - 3 : ℕ)) : ℤ) = (n : ℤ) - 3 := by omega
    rw [← hk]
    exact unitSplitStaticRadiusBound_of_selfsimilarGen
      (prop171StepThreeAssembly
        (orientedNormalizedRowsThree_of_children orientedRegularShiftedRowThree
          scaledOrientedRowThree)
        coneLinkThreeAreaBound_proved n h3 hW3 (splitConeLimitStatementGen'_three_proved n)
        (A + 1))

/-- **Proposition 17.1 in dimension `n ≥ 2` over hLim-Gen at `n`.** Proposition 17.3
(`prop173StatementGen_of_hLimGen`) → unit static bound at `k = n - 2` → all scales → the working
assumption at `Δ = 3` (with `Prop_eps_reg_codim_2` = `epsRegCodimTwoDomain`) → the primed hStep
→ closed-unit Proposition 17.1 → canonical frame. -/
theorem prop171Gen_of_hLimGen_at {n : ℕ} (hn : 2 ≤ n)
    (hLim : CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n) :
    Prop171StatementGen.{u} n := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  have h173 := prop173StatementGen_of_hLimGen hLim
  have hUnit2 : ∀ A : ℝ, UnitSplitStaticRadiusBound.{u} (EuclideanSpace ℝ (Fin n))
      ((n - 2 : ℕ) : ℤ) A := fun A =>
    unitSplitStaticRadiusBound_of_selfsimilarGen (h173 hdim (A + 1))
  have hW3 : WorkingAssumptionStatement.{u} (EuclideanSpace ℝ (Fin n)) 3 :=
    workingAssumptionThree_of_allScalesGen hdim hn
      (splitStaticRadiusBoundAllScales_of_unit hUnit2) epsRegCodimTwoDomain
  refine prop171CanonicalTransport n (prop171_of_unitGen epsRegCodimTwoDomain ?_)
  rw [hdim]
  exact unitSplitStaticRadiusBound_three_of_workingAssumption hn hW3

/-- **hOther over hLim-Gen alone.** `Prop171OtherDimensionsStatement` from
`CentredSplitStaticEntropyLimitStatementGen ℝⁿ n` for `n ≥ 2`, `n ≠ 4`; no other premise. -/
theorem prop171OtherDimensions_of_hLimGen
    (hLim : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n) :
    Prop171OtherDimensionsStatement.{u} :=
  fun n hn h4 => prop171Gen_of_hLimGen_at hn (hLim n hn h4)

/-- **The box hypothesis `hcsr` over hLim-Gen (`n ≥ 2`, `n ≠ 4`) and Proposition 17.1 at
`n = 4`.** Dimensions `n ≤ 1` are `prop171Gen_of_le_one`; Corollary 17.2 is
`canonicalSplittingRegularityFour_of_prop171Gen`. -/
theorem canonicalSplittingRegularityFour_of_hLimGen_and_four
    (hLim : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CentredSplitStaticEntropyLimitStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (h4 : Prop171StatementGen.{0} 4) :
    CanonicalSplittingRegularityFourStatement := by
  refine canonicalSplittingRegularityFour_of_prop171Gen fun n _ => ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact prop171Gen_of_le_one (by omega)
  · by_cases hn4 : n = 4
    · subst hn4
      exact h4
    · exact prop171OtherDimensions_of_hLimGen hLim n hn hn4

/-- **The box hypothesis `hcsr` over hLim-Gen in every dimension `n ≥ 2`** (the `n = 4`
instance through `prop171Gen_of_hLimGen_at`). -/
theorem canonicalSplittingRegularityFour_of_hLimGen
    (hLim : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticEntropyLimitStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n) :
    CanonicalSplittingRegularityFourStatement :=
  canonicalSplittingRegularityFour_of_hLimGen_and_four (fun n hn _ => hLim n hn)
    (prop171Gen_of_hLimGen_at (by norm_num) (hLim 4 (by norm_num)))

end RicciFlow.Bamler.Structure
