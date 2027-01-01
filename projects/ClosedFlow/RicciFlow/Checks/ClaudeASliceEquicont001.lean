/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostConeSliceEquicontinuityProof

/-! # Axiom audit for `AlmostConeSliceEquicontinuityProof.lean` -/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

universe u uE

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The §16 almost-cone slice (`CodimTwoAlmostConeSliceStatement`), unconditional.** -/
theorem codimTwoAlmostConeSlice (n : ℕ) : CodimTwoAlmostConeSliceStatement.{u} E n := by
  intro _
  exact codimTwoAlmostConeSlice_of_equicontinuity (almostConeSliceDefectSliceEquicontinuity _)

end RicciFlow.Bamler.Structure

#print axioms RicciFlow.Bamler.Structure.almostConeSliceDefectSliceEquicontinuity
#print axioms RicciFlow.Bamler.Structure.almostConeSliceDefectSliceEquicontinuity_of_weighted
#print axioms RicciFlow.Bamler.Structure.almostConeSliceWeightedDefectEquicontinuity_of_cores
#print axioms RicciFlow.Bamler.Structure.codimTwoAlmostConeSlice
