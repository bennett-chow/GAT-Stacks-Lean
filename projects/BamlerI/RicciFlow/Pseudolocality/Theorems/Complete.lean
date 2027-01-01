/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Theorems.CompleteNormalized
import RicciFlow.Pseudolocality.Theorems.PureCurvature

/-! # Complete-manifold pseudolocality with all analytic producers discharged -/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Pseudolocality
universe u

/-- The exact Revision 48 complete P+ theorem. Its constants depend only on
n and a, and no kernel, derivative bound or cutoff producer is assumed. -/
theorem complete_pseudolocality_plus {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) : CompletePseudolocalityPlus.{u} n a := by
  cases n with
  | zero => omega
  | succ m =>
    apply completePseudolocalityPlus_iff_normalized.mpr
    exact normalized_complete_pseudolocality (by omega) ha

/-- The exact Revision 48 complete pure a/t theorem. Its constants may differ
from those in P+, as permitted by the original contract. -/
theorem complete_pseudolocality_zero {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) : CompletePseudolocalityZero.{u} n a := by
  apply completePseudolocalityZero_of_plus ha
  exact complete_pseudolocality_plus hn (by linarith)

/-- The original universally quantified complete P+ proposition is proved. -/
theorem complete_pseudolocality : completePseudolocalityStatement.{u} :=
  fun _ hn _ ha => complete_pseudolocality_plus hn ha

/-- The original universally quantified complete pure proposition is proved. -/
theorem complete_pure_pseudolocality : completePurePseudolocalityStatement.{u} :=
  fun _ hn _ ha => complete_pseudolocality_zero hn ha

end RicciFlow.Pseudolocality
