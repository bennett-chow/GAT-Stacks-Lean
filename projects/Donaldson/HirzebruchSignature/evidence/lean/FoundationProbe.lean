import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Geometry.Manifold.Bordism
import DifferentialGeometry.Tensor.Exterior.Cochain

#check exteriorPower.hodgeStar
#print axioms exteriorPower.hodgeStar
#check sigPos
#check sigNeg
#check QuadraticForm.sigPos_add_sigNeg_add_radical
#print axioms QuadraticForm.sigPos_add_sigNeg_add_radical
#check ContinuousLinearMap.IsFredholm
#check ContinuousLinearMap.IsFredholm.index_comp
#print axioms ContinuousLinearMap.IsFredholm.index_comp
#check SingularManifold
#check DifferentialGeometry.DifferentialForm.deRhamCohomology
#print axioms DifferentialGeometry.DifferentialForm.deRhamCohomology
#check DifferentialGeometry.DifferentialForm.pullbackCohomologyMap_comp
#print axioms DifferentialGeometry.DifferentialForm.pullbackCohomologyMap_comp
