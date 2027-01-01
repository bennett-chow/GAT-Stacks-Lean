/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantDisplacementPrimeChain
import RicciFlow.Bamler.Structure.Thm1560RowTransplantDisplacementPrimeVolume

/-! # Theorem 15.60, (F3′): the displacement of the row slices on an interior window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
TeX lines 5470–5507.

`thm1560RowTransplantDisplacement'`: the leaf `Thm1560RowTransplantDisplacementStatement'`
(`Thm1560RowTransplantFamilyConvergenceChildrenPrime`), from the assembly
`thm1560RowTransplantDisplacement'_of_children` over (D) `thm1560LocalChartsDisplacement`
and (S) `thm1560LocalChartsSliceVolume`.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(F3′), proved.** -/
theorem thm1560RowTransplantDisplacement' : Thm1560RowTransplantDisplacementStatement'.{u} E :=
  thm1560RowTransplantDisplacement'_of_children thm1560LocalChartsDisplacement
    thm1560LocalChartsSliceVolume

end RicciFlow.Bamler.Structure
