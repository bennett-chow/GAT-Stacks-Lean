import Continuation.DeterminantThom.Calibration.Primitivity.PositiveDeterminantNormalization

/-! Nonvanishing of the actual Thom producers, with an explicit point of the base. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology
open IndexTheory.Index IndexTheory.Index.Spin4

namespace Smoothability.DeterminantThom

/-- The calibrated local class is nonzero, witnessed by its original positive cap pairing. -/
theorem positiveThomClass_ne_zero : SpinCIndexProComplexCalibration.positiveThomClass ≠ 0 := by
  intro h
  have hc := SpinCIndexProComplexCalibration.positiveThomClass_cap_positiveGenerator
  rw [h, map_zero, LinearMap.zero_apply, map_zero] at hc
  exact zero_ne_one hc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

/-- A point in the actual base witnesses nonzero normalized relative Thom class. -/
theorem thomClass_ne_zero (x : M) : DeterminantIntegralClass4.thomClass C ≠ 0 := by
  intro h
  have hf := DeterminantThomNormalization4.thomClass_fiber C x
  rw [h, map_zero] at hf
  exact ComplexLocalThomClass.normalizedClass_ne_zero hf.symm

/-- The calibrated global class is nonzero on every inhabited actual determinant bundle. -/
theorem positiveDeterminantThomClass_ne_zero (x : M) :
    SpinCIndexProPositiveDeterminantClass.positiveDeterminantThomClass C ≠ 0 := by
  intro h
  have hf := SpinCIndexProPositiveDeterminantClass.positiveDeterminantThomClass_fiber C x
  rw [h, map_zero] at hf
  exact positiveThomClass_ne_zero hf.symm

end Smoothability.DeterminantThom
