import IndexTheory.Index.ActualCoulombChartFormula4
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CoulombFrozenFrameAlgebra4
open CoulombPrincipalSymbol4 FlatCoulombEnergy4
open scoped BigOperators
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- The coordinate principal expression equals the directional expression. -/
theorem principal_eq_directional (W : Fin 4 → X) (T : X →L[ℝ] R4) :
    (∑ k, ChartCoefficientAlgebra.principalCoefficient W
      (fun r => coulombSymbol (coordinateDirection r)) k
        (T (EuclideanSpace.single k 1))) =
      ∑ r, coulombSymbol (coordinateDirection r) (T (W r)) := by
  have h := ChartCoefficientAlgebra.sum_directional_eq_coefficients W
    (fun r => coulombSymbol (coordinateDirection r)) (fun _ => 0) T (0:R4)
  simpa only [zero_apply,add_zero,ChartCoefficientAlgebra.zeroOrderCoefficient,
    ContinuousLinearMap.comp_zero,Finset.sum_const_zero] using h.symm

/-- Reexpressing the variable directions in an arbitrary actual frozen basis
preserves the whole principal operator exactly. -/
theorem principal_frozen_basis (E : R4 ≃L[ℝ] X) (W : Fin 4 → X)
    (T : X →L[ℝ] R4) :
    (∑ k, ChartCoefficientAlgebra.principalCoefficient (fun r => E.symm (W r))
      (fun r => coulombSymbol (coordinateDirection r)) k
        (T (E (coordinateDirection k)))) =
      ∑ r, coulombSymbol (coordinateDirection r) (T (W r)) := by
  have h := principal_eq_directional (fun r => E.symm (W r))
    (T.comp E.toContinuousLinearMap)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,coordinateDirection] using h

end IndexTheory.Index.CoulombFrozenFrameAlgebra4
#print axioms IndexTheory.Index.CoulombFrozenFrameAlgebra4.principal_frozen_basis
#lint- only unusedArguments simpNF synTaut
