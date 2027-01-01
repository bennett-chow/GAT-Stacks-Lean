/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreChartsGenSplit
import RicciFlow.Bamler.Structure.CentredForwardCompactnessGenProof
import RicciFlow.Bamler.Structure.CentredSplitStaticFiberLimitAssemblyGenProof
import RicciFlow.Bamler.Structure.BoxesOverHLimGenLeaves
import RicciFlow.Bamler.Structure.SpineCSRFourOverHLimGen

/-! # The general-`n` spine over its three open leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(lines 7095–7161) and the reductions of Propositions 17.1/17.3 and Corollary 17.2. Assembly glue
only; no new mathematics.

The three open leaves, each over `ℝⁿ` for every `n ≥ 2`:

* A `CentredPastFlatChartsStatementGen` (past flat charts, lines 7101–7146);
* C `CentredForwardCoordinatesStatementGen` at the source floor `fiberFloorGen (n - 2)`
  (the coordinates at the centre slice, lines 7128–7129);
* hDevWA `WeakBckwdsFlatDevelopmentWAStatement` (the flat development at `Δ = 2`,
  lines 7183–7298).

Every other node of the spine is proved:

* child B `forwardFlatChartsGen` (inside `centredFlatCoreGen_of_openChildren` and
  `centredFlatCoreChartsGen_of_openChildren`);
* child AA `centredForwardCompactnessGen`;
* child Asm `centredSplitStaticFiberLimitAssemblyGen`;
* child 2a `centredBlowDownChartsGen_of_children` over the unit-scale flat core charts;
* the blow-down `centredBlowDownEntropyGen_of_children` over child 2a and
  `lemWeakBckwdsPseudoWA_of_dev hDevWA`
  (inside `centredSplitStaticEntropyLimitGen_of_coreChildren`).

Results:

* `hLimGen_of_spineLeaves_at`, `hLimGen_of_spineLeaves`: hLim-Gen
  (`CentredSplitStaticEntropyLimitStatementGen ℝⁿ n`) for every `n ≥ 2`;
* `canonicalSplittingRegularityThree_of_spineLeaves`: CSR`(n, 3)` for every `n`;
* `canonicalSplittingRegularityFour_of_spineLeaves`: CSR`(n, 4)` for every `n` (the `hcsr`
  binder of the Box 2.16/2.18/2.18(e) closers);
* the boxes 2.4(b), 2.5, Addendum 2.7, 2.10 and 2.11 (`bamStruct_*_of_spineLeaves`).
-/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- **hLim-Gen in dimension `n ≥ 2` over the three spine leaves at `n`.** Core and unit-scale
flat core charts from A and C (child B proved); child 1 from the core, the proved forward
compactness (AA) and the proved assembly (Asm); the blow-down charts (2a) from the core charts;
the blow-down entropy from 2a and hDevWA. -/
theorem hLimGen_of_spineLeaves_at {n : ℕ}
    (hA : CentredPastFlatChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hC : CentredForwardCoordinatesStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
      (fiberFloorGen (n - 2)))
    (hDevWA : WeakBckwdsFlatDevelopmentWAStatement.{u} (EuclideanSpace ℝ (Fin n))) :
    CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n :=
  centredSplitStaticEntropyLimitGen_of_coreChildren centredSplitStaticFiberLimitAssemblyGen
    (centredFlatCoreGen_of_openChildren hA hC) (centredForwardCompactnessGen n)
    (centredBlowDownChartsGen_of_children (centredFlatCoreChartsGen_of_openChildren hA hC))
    hDevWA

/-- **hLim-Gen for every `n ≥ 2` over the three spine leaves** A, C and hDevWA. -/
theorem hLimGen_of_spineLeaves
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{u} (EuclideanSpace ℝ (Fin n))) :
    ∀ n : ℕ, 2 ≤ n →
      CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n :=
  fun n hn => hLimGen_of_spineLeaves_at (hA n hn) (hC n hn) (hDevWA n hn)

/-- **CSR`(n, 3)` in every dimension over the three spine leaves.** -/
theorem canonicalSplittingRegularityThree_of_spineLeaves
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{u} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3 :=
  csrThree_all_of_hLimGen (hLimGen_of_spineLeaves hA hC hDevWA)

/-- **CSR`(n, 4)` in every dimension (`hcsr` of the Box 2.16/2.18/2.18(e) closers) over the
three spine leaves.** -/
theorem canonicalSplittingRegularityFour_of_spineLeaves
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    CanonicalSplittingRegularityFourStatement :=
  canonicalSplittingRegularityFour_of_hLimGen (hLimGen_of_spineLeaves hA hC hDevWA)

/-- **Box #2, Bamler III Addendum 2.7**, over the three spine leaves. -/
theorem bamStruct_add_2_7_of_spineLeaves
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_add_2_7_Statement :=
  bamStruct_add_2_7_of_csrThree (canonicalSplittingRegularityThree_of_spineLeaves hA hC hDevWA)

/-- **Box #3, Bamler III Theorem 2.10**, over the three spine leaves. -/
theorem bamStruct_thm_2_10_of_spineLeaves
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_thm_2_10_Statement :=
  bamStruct_thm_2_10_of_csrThree (canonicalSplittingRegularityThree_of_spineLeaves hA hC hDevWA)

/-- **Box #4, Bamler III Theorem 2.11**, over the three spine leaves. -/
theorem bamStruct_thm_2_11_of_spineLeaves
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_csrThree (canonicalSplittingRegularityThree_of_spineLeaves hA hC hDevWA)

/-- **Box #6, Bamler III Theorem 2.5 (`ℛ ⊆ ℛ*`)**, over the three spine leaves. -/
theorem bamStruct_thm_2_5_of_spineLeaves
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_thm_2_5_Statement :=
  bamStruct_thm_2_5_of_csrThree (canonicalSplittingRegularityThree_of_spineLeaves hA hC hDevWA)

/-- **Box #8, Bamler III Theorem 2.4(b)**, over the three spine leaves. -/
theorem bamStruct_thm_2_4b_of_spineLeaves
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n))) :
    BamStructBoxes.bamStruct_thm_2_4b_Statement :=
  bamStruct_thm_2_4b_of_csrThree (canonicalSplittingRegularityThree_of_spineLeaves hA hC hDevWA)

end RicciFlow.Bamler.Structure
