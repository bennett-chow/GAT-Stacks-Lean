/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ImprovedL2

/-! # Continuous entropy dependence of the actual improved L2 coefficient

The coefficient already used in both inequalities of III `Prop_improved_L2`
satisfies the paper's continuous-constant convention. No replacement coefficient
or change of the proved integrands, time band or exponent range is needed.
-/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.Structure

/-- For each dimension, the SAME coefficient in both improved estimates is
continuous in the Nash entropy budget on the whole real line. The numerical
statement includes n=0; this does not extend the geometric estimate to n=0. -/
theorem continuous_improvedL2Constant (n : ℕ) : Continuous (improvedL2Constant n) := by
  have hpotential : Continuous (weightedPotentialLowerConstant n) := by
    unfold weightedPotentialLowerConstant
    fun_prop
  have hsource : Continuous (weightedEnergySourceConstant n) := by
    unfold weightedEnergySourceConstant
    fun_prop
  have hboundary : Continuous (weightedEnergyBoundaryConstant n) := by
    unfold weightedEnergyBoundaryConstant
    fun_prop
  have hcurvature : Continuous (weightedCurvatureTimeConstant n) := by
    unfold weightedCurvatureTimeConstant
    fun_prop
  have hbracket : Continuous (weightedBracketScalarTimeConstant n) := by
    unfold weightedBracketScalarTimeConstant
    fun_prop
  have htime : Continuous (improvedL2TimeConstant n) := by
    unfold improvedL2TimeConstant
    fun_prop
  have hslice : Continuous (improvedL2SliceConstant n) := by
    unfold improvedL2SliceConstant
    fun_prop
  exact continuous_const.max (htime.max hslice)

end RicciFlow.Bamler.Structure
