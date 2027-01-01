/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BoxesOverCSRThree
import RicciFlow.Bamler.Structure.CSRThreeOfHLimGen
import RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitGenClosure

/-! # ConeALE boxes #2, #3, #4, #6 and #8 over the three hLim-Gen leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. Assembly glue only; no new mathematics.

* `csrThree_all_of_hLimGen`: Assumption 15.6 at `Δ = 3` in every dimension
  (`∀ n [NeZero n], CanonicalSplittingRegularity n 3`, the `hcsr` binder of the
  `_of_csrThree` box closers) from hLim-Gen over `ℝⁿ` for every `n ≥ 2`, including `n = 4`
  (`canonicalSplittingRegularityThree_of_hLimGen_at`); `n ≤ 1` is free
  (`canonicalSplittingRegularityThree_of_le_one`).
* `csrThree_all_of_hLimGenLeaves`: the same over the three stage leaves of
  `centredSplitStaticEntropyLimitGen_of_stageChildren` (proof of `Lem_improve_rrm_10`,
  lines 7095–7161) over `ℝⁿ`, `n ≥ 2`: the static split limit with complete fiber
  (`CentredSplitStaticLimitStatementGen`), the blow-down charts
  (`CentredBlowDownChartsStatementGen`) and the flat development at `Δ = 2`
  (`WeakBckwdsFlatDevelopmentWAStatement`, lines 7183–7298).
* The boxes Addendum 2.7, Theorems 2.10, 2.11, 2.5 and 2.4(b) over exactly those three leaves.
-/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- **Assumption 15.6 at `Δ = 3` in every dimension from hLim-Gen in every dimension
`n ≥ 2`.** For `n ≥ 2` (including `n = 4`) this is
`canonicalSplittingRegularityThree_of_hLimGen_at`; for `n ≤ 1` it is
`canonicalSplittingRegularityThree_of_le_one`. -/
theorem csrThree_all_of_hLimGen
    (hLim : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n) :
    ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3 := fun n _ => by
  by_cases hn : 2 ≤ n
  · exact canonicalSplittingRegularityThree_of_hLimGen_at hn (hLim n hn)
  · exact canonicalSplittingRegularityThree_of_le_one (by omega)

/-- **Assumption 15.6 at `Δ = 3` in every dimension over the three hLim-Gen leaves** over
`ℝⁿ`, `n ≥ 2`: the static split limit with complete fiber, the blow-down charts and the flat
development at `Δ = 2` (`centredSplitStaticEntropyLimitGen_of_stageChildren`). -/
theorem csrThree_all_of_hLimGenLeaves
    (hLimit : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hCharts : ∀ n : ℕ, 2 ≤ n →
      CentredBlowDownChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{u} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3 :=
  csrThree_all_of_hLimGen fun n hn =>
    centredSplitStaticEntropyLimitGen_of_stageChildren (hLimit n hn) (hCharts n hn) (hDevWA n hn)

/-- **Box #2, Bamler III Addendum 2.7**, over the three hLim-Gen leaves. -/
theorem bamStruct_add_2_7_of_hLimGenLeaves
    (hLimit : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticLimitStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hCharts : ∀ n : ℕ, 2 ≤ n →
      CentredBlowDownChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_add_2_7_Statement :=
  bamStruct_add_2_7_of_csrThree (csrThree_all_of_hLimGenLeaves hLimit hCharts hDevWA)

/-- **Box #3, Bamler III Theorem 2.10**, over the three hLim-Gen leaves. -/
theorem bamStruct_thm_2_10_of_hLimGenLeaves
    (hLimit : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticLimitStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hCharts : ∀ n : ℕ, 2 ≤ n →
      CentredBlowDownChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_csrThree (csrThree_all_of_hLimGenLeaves hLimit hCharts hDevWA)

/-- **Box #4, Bamler III Theorem 2.11**, over the three hLim-Gen leaves. -/
theorem bamStruct_thm_2_11_of_hLimGenLeaves
    (hLimit : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticLimitStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hCharts : ∀ n : ℕ, 2 ≤ n →
      CentredBlowDownChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_csrThree (csrThree_all_of_hLimGenLeaves hLimit hCharts hDevWA)

/-- **Box #6, Bamler III Theorem 2.5 (`ℛ ⊆ ℛ*`)**, over the three hLim-Gen leaves. -/
theorem bamStruct_thm_2_5_of_hLimGenLeaves
    (hLimit : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticLimitStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hCharts : ∀ n : ℕ, 2 ≤ n →
      CentredBlowDownChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  bamStruct_thm_2_5_of_csrThree (csrThree_all_of_hLimGenLeaves hLimit hCharts hDevWA)

/-- **Box #8, Bamler III Theorem 2.4(b)**, over the three hLim-Gen leaves. -/
theorem bamStruct_thm_2_4b_of_hLimGenLeaves
    (hLimit : ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticLimitStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hCharts : ∀ n : ℕ, 2 ≤ n →
      CentredBlowDownChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_thm_2_4b_Statement :=
  bamStruct_thm_2_4b_of_csrThree (csrThree_all_of_hLimGenLeaves hLimit hCharts hDevWA)

end RicciFlow.Bamler.Structure
