import IndexTheory
import IndexTheory.Skeleton
import Mathlib.Tactic.Linter

/-! Reproducible trust and declaration-linter queries for the delivered code. -/

#print axioms IndexTheory.eulerPolynomial4_traceFree
#print axioms IndexTheory.eulerPolynomial4_weylTensor
#print axioms IndexTheory.eulerDensity4_weylOperator
#print axioms IndexTheory.eulerDensity4_ricciFlat
#print axioms IndexTheory.ricciFlat_energy_of_normalized_identity
#print axioms IndexTheory.eulerPolynomial4_roundSphere
#print axioms IndexTheory.eulerPolynomial4_surfaceProduct
#print axioms IndexTheory.angularCoefficientCancellation
#print axioms IndexTheory.CurvatureCoordinates4.pfaffianCoefficient_eq_eulerPolynomial
#print axioms IndexTheory.exteriorDerivative_combineAngularNumerators4
#print axioms IndexTheory.metricEulerDensity4
#print axioms IndexTheory.Skeleton.ClosedFormula
#print axioms IndexTheory.Skeleton.ALEFormula
#print axioms IndexTheory.Skeleton.RicciFlatALEEnergyFormula
#print axioms IndexTheory.Skeleton.ALEConclusions
#print axioms IndexTheory.Skeleton.ClosedTheoremGoal

#check IndexTheory.metricEulerDensity4
#check IndexTheory.Skeleton.ClosedFormula
#check IndexTheory.Skeleton.CurvatureIntegrable
#check IndexTheory.Skeleton.ALEFormula
#check IndexTheory.Skeleton.RicciFlatALEEnergyFormula
#check IndexTheory.Skeleton.ALEConclusions
#check IndexTheory.Skeleton.ClosedTheoremGoal

#lint- only unusedArguments simpNF synTaut in IndexTheory.Algebra.Normalization
#lint- only unusedArguments simpNF synTaut in IndexTheory.Algebra.CurvatureCoordinates4
#lint- only unusedArguments simpNF synTaut in IndexTheory.Geometry.EulerDensity4
#lint- only unusedArguments simpNF synTaut in IndexTheory.Geometry.AngularCombination4
#lint- only unusedArguments simpNF synTaut in IndexTheory.Skeleton.Targets
