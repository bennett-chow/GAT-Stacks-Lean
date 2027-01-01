/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueMapsCoreTendstoClean
import RicciFlow.Bamler.Structure.RowSliceRegularConvergenceProof

/-! # Bridge between the two forms of the gluing core with point convergence

`LimitRowGlueMapsCoreTendstoStatement'` (import-clean) and `LimitRowGlueMapsCoreTendstoStatement`
have the same content: `LimitRowAlongPointsConverge` and `LimitRowPointsConvergeWithin` have the
same body.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The unprimed statement gives the import-clean one. -/
theorem limitRowGlueMapsCoreTendsto'_of_unprimed
    (h : LimitRowGlueMapsCoreTendstoStatement.{u} E) :
    LimitRowGlueMapsCoreTendstoStatement'.{u} E :=
  h

/-- The import-clean statement gives the unprimed one. -/
theorem limitRowGlueMapsCoreTendsto_of_primed
    (h : LimitRowGlueMapsCoreTendstoStatement'.{u} E) :
    LimitRowGlueMapsCoreTendstoStatement.{u} E :=
  h

end RicciFlow.Bamler.Structure
