/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Theorems.ClosedConditionalEndpoints
import RicciFlow.Analysis.Heat.Evolving.KernelRicciPseudolocality
import RicciFlow.Analysis.Heat.Evolving.KernelRescaling

/-! # Closed pseudolocality with the shared kernel producers discharged -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open scoped Manifold
namespace RicciFlow.Pseudolocality
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
universe u

/-- The exact Revision 48 closed P+ theorem, with universal constants and no
supplied kernel or scaling producer assumptions. -/
theorem closed_pseudolocality_plus {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) : ClosedPseudolocalityPlus.{u} n a := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simp only [finrank_euclideanSpace_fin]; omega⟩
  apply closed_pseudolocality_plus_of_shared_producers
    (fun _ _ _ _ _ _ _ _ S b c => exists_unique_closed_ricci_kernel_for_pseudolocality S b c)
    (fun _ _ _ _ _ _ _ g K b c scale hscale t₀ =>
      parabolic_kernel_rescaling g K b c scale hscale t₀)
    hn ha

/-- The exact Revision 48 closed pure a/t theorem. -/
theorem closed_pseudolocality_zero {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) : ClosedPseudolocalityZero.{u} n a := by
  apply closedPseudolocalityZero_of_plus ha
  exact closed_pseudolocality_plus hn (by linarith)

/-- The original universally quantified closed P+ proposition is proved. -/
theorem closed_pseudolocality : closedPseudolocalityStatement.{u} :=
  fun _ hn _ ha => closed_pseudolocality_plus hn ha

/-- The original universally quantified closed pure proposition is proved. -/
theorem closed_pure_pseudolocality : closedPurePseudolocalityStatement.{u} :=
  fun _ hn _ ha => closed_pseudolocality_zero hn ha

end RicciFlow.Pseudolocality
