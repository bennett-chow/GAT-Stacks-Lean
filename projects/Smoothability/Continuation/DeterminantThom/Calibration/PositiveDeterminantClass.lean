import Continuation.DeterminantThom.Calibration.ComplexCalibrationCanonical
import Continuation.DeterminantThom.Donor.SpinCDeterminantIntegralClass4

/-! Original model-simplex and calibrated determinant-class producer. -/


noncomputable section

namespace SpinCIndexProPositiveDeterminantClass

open Bundle Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology
open IndexTheory.Index.Spin4
open SpinCIndexProComplexCalibration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) [CompactSpace M]

/-- A Thom class on the same original pair with the standard complex sign. -/
def positiveDeterminantThomClass :
    integralRelativeCohomology 2 (DeterminantIntegralClass4.puncturedDeterminant C) :=
  calibrationSign • DeterminantIntegralClass4.thomClass C

/-- The actual zero-section pullback, with no curvature or index input. -/
def positiveDeterminantClass : integralSingularCohomology 2 M :=
  integralSingularCohomologyMap 2 (DeterminantIntegralClass4.zeroSection C)
    (integralRelativeToAbsoluteCohomology 2
      (DeterminantIntegralClass4.puncturedDeterminant C) (positiveDeterminantThomClass C))

/-- Calibration commutes with the actual zero-section and relative maps. -/
theorem positiveDeterminantClass_eq_signed :
    positiveDeterminantClass C = calibrationSign • DeterminantIntegralClass4.firstChernClass C := by
  simp only [positiveDeterminantClass, positiveDeterminantThomClass,
    map_zsmul, DeterminantIntegralClass4.firstChernClass]

end SpinCIndexProPositiveDeterminantClass
