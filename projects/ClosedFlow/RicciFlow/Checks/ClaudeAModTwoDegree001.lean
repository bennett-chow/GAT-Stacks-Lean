/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.ModTwoDegree
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegree

/-! Check: `SmoothMapEvenFiberStatement` closed over the mod-2 degree child. -/

set_option autoImplicit false
universe u uE

namespace RicciFlow.Checks.ClaudeAModTwoDegree001

open RicciFlow.Analysis.Manifold RicciFlow.Bamler.Structure

/-- `SmoothMapEvenFiberStatement` from the posited mod-2 degree child. -/
theorem smoothMapEvenFiberStatement_of_modTwoDegree
    (hdeg : ModTwoDegreeConstantStatement.{u, uE, 0}) :
    SmoothMapEvenFiberStatement.{u, uE} := by
  intro E _ _ _ n k M _ _ _ _ _ hn hk φ hφ
  have : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × (Fin k → ℝ))).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  exact hφ.ae_finite_even_preimage_of_modTwoDegree hdeg _
    (by rw [hn, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]; omega)

end RicciFlow.Checks.ClaudeAModTwoDegree001

#print axioms RicciFlow.Checks.ClaudeAModTwoDegree001.smoothMapEvenFiberStatement_of_modTwoDegree
