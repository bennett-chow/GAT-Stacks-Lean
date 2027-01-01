/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramStep
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenBandHeat
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenBranchBoundsGrowth
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenCalibration
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenShiftedSplitting
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenScaleStaticClosed

/-! # Quantitative passing data for `k = n - 2` coordinates, closed

Bamler III, arXiv:2009.03243v2, `Cl_rprime_A` with `Prop_Transformation_Theorem`. Every child
of the strong branch and of staticity is proved:

* the Gram improvement (`splitStoppingGramImprovementGen_of_gramStepChildren`) from the band
  heat error, the branch bounds and the calibration;
* the strong branch (`splitPassingStrongBranchGen_of_inputs`) from the shifted strong splitting
  and the Gram improvement;
* the quantitative full passing (`splitFullPassingQuantGen_of_children`) from the strong branch
  and `splitPassingScaleStaticGen`.
-/

namespace RicciFlow.Bamler.Structure

universe u uE

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The strict Gram improvement at passing radii, `k = n - 2`, unconditional.** -/
theorem splitStoppingGramImprovementGen (n : ℕ) :
    SplitStoppingGramImprovementStatementGen.{u} E n :=
  splitStoppingGramImprovementGen_of_gramStepChildren splitPrefixBandHeatErrorStatementGen_holds
    (fun l => splitPrefixBranchBoundsGen n l) splitPrefixCalibrationStatementGen_holds

/-- **The strong branch at a passing point, `k = n - 2`, unconditional.** -/
theorem splitPassingStrongBranchGen (n : ℕ) : SplitPassingStrongBranchStatementGen.{u} E n :=
  splitPassingStrongBranchGen_of_inputs (splitShiftedStrongSplittingStatementGen n)
    (splitStoppingGramImprovementGen n)

/-- **Quantitative passing data at every scale, `k = n - 2`, unconditional.** -/
theorem splitFullPassingQuantGen (n : ℕ) : SplitFullPassingQuantStatementGen.{u} E n :=
  splitFullPassingQuantGen_of_children (splitPassingStrongBranchGen n)
    (splitPassingScaleStaticGen n)

/-- **Passing data at every scale, `k = n - 2`, unconditional.** -/
theorem splitFullPassingGen (n : ℕ) : SplitFullPassingStatementGen.{u} E n :=
  splitFullPassingGen_of_children (splitPassingStrongBranchGen n) (splitPassingScaleStaticGen n)

end RicciFlow.Bamler.Structure
