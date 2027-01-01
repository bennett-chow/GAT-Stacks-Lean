import Continuation.DeterminantThom.Calibration.Primitivity.IntegralModelPrimitivity
import Continuation.DeterminantThom.Calibration.IntegralEuclideanModelSimplex

/-! Original integral model-simplex primitivity and positive Thom normalization. -/


noncomputable section
open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralPositiveFundamentalClass4
open IntegralModelPrimitivity4 IntegralEuclideanModelSimplex

theorem integralEuclideanModelSimplex_generator (n : ℕ) :
    Function.Bijective (fun z : ℤ => z • integralEuclideanModelSimplex n) := by
  let e := (integralEuclideanModelIso n).toLinearEquiv
  have h := Function.Bijective.of_comp_iff' e.bijective
    (fun z : ℤ => z • integralEuclideanModelSimplex n)
  have he : e (integralEuclideanModelSimplex n) = IntegralModelSimplex.integralModelSimplex n :=
    integralEuclideanModelIso_modelSimplex n
  apply h.mp
  simpa only [Function.comp_def, map_zsmul, he] using integralModelSimplex_generator n

end IndexTheory.SpinCIndex.IntegralPositiveFundamentalClass4
