import Continuation.DeterminantThom.Calibration.Primitivity.IntegralCoordinateDimensionDrop
import Continuation.DeterminantThom.Calibration.Primitivity.IntegralCoordinateModelComparison
import Continuation.DeterminantThom.Calibration.Primitivity.IntegralModelInterval

/-! Original integral model-simplex primitivity and positive Thom normalization. -/


noncomputable section
namespace IndexTheory.SpinCIndex.IntegralModelPrimitivity4
open IntegralCoordinateSimplex IntegralCoordinateDimensionDrop
open IntegralCoordinateModelComparison IntegralModelInterval IntegralModelSimplex

theorem coordinatePointClass_generator (n : ℕ) :
    Function.Bijective (fun z : ℤ => z • coordinatePointClass n) := by
  induction n with
  | zero =>
      exact (coordinatePointClass_generator_iff_model 0).mpr integralModelSimplex_zero_generator
  | succ n ih => exact coordinatePointClass_generator_succ n ih

theorem integralModelSimplex_generator (n : ℕ) :
    Function.Bijective (fun z : ℤ => z • integralModelSimplex n) :=
  (coordinatePointClass_generator_iff_model n).mp (coordinatePointClass_generator n)

end IndexTheory.SpinCIndex.IntegralModelPrimitivity4
