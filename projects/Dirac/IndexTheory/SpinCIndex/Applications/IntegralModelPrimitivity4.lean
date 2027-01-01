import IndexTheory.SpinCIndex.Applications.IntegralCoordinateDimensionDrop
import IndexTheory.SpinCIndex.Applications.IntegralCoordinateModelComparison
import IndexTheory.SpinCIndex.Applications.IntegralModelInterval

/-!
# Primitivity of the original coefficient-one model simplex

The actual dimension-drop equivalences preserve the barycentric simplex
class. The base interval has original integer coordinate +1. The exact
coordinate-to-model comparison therefore proves primitivity in every positive
dimension, in particular for the fixed four-simplex required by O01.
No abstract generator, real nonzero inference, integration or index formula
is a premise. The model is precisely IntegralModelSimplex.integralModelSimplex.
-/
noncomputable section
namespace IndexTheory.SpinCIndex.IntegralModelPrimitivity4
open IntegralCoordinateSimplex IntegralCoordinateDimensionDrop
open IntegralCoordinateModelComparison IntegralModelInterval IntegralModelSimplex

theorem coordinatePointClass_generator (n : ℕ) :
    Function.Bijective (fun z : ℤ => z • coordinatePointClass n) := by
  induction n with
  | zero => exact (coordinatePointClass_generator_iff_model 0).mpr integralModelSimplex_zero_generator
  | succ n ih => exact coordinatePointClass_generator_succ n ih

theorem integralModelSimplex_generator (n : ℕ) :
    Function.Bijective (fun z : ℤ => z • integralModelSimplex n) :=
  (coordinatePointClass_generator_iff_model n).mp (coordinatePointClass_generator n)

theorem integralModelSimplex_four_generator :
    Function.Bijective (fun z : ℤ => z • integralModelSimplex 3) :=
  integralModelSimplex_generator 3

end IndexTheory.SpinCIndex.IntegralModelPrimitivity4
