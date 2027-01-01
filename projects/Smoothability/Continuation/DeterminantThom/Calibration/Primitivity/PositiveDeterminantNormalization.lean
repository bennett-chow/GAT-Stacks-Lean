import Continuation.DeterminantThom.Calibration.Primitivity.CalibrationNormalization
import Continuation.DeterminantThom.Calibration.PositiveDeterminantClass
import Continuation.DeterminantThom.Donor.SpinCDeterminantThomNormalization4

/-! Original integral model-simplex primitivity and positive Thom normalization. -/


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


/-- Every literal original fiber has the previously calibrated local class. -/
theorem positiveDeterminantThomClass_fiber (x : M) :
    integralRelativeCohomologyMap 2
      (DeterminantThomNormalization4.fiberInclusion C x)
      (DeterminantThomNormalization4.fiberInclusion_punctured C x)
      (positiveDeterminantThomClass C) = positiveThomClass := by
  simp only [positiveDeterminantThomClass, map_zsmul,
    DeterminantThomNormalization4.thomClass_fiber, positiveThomClass]

/-- Fiber normalization uses the positive coefficient-one complex model. -/
theorem positiveDeterminantThomClass_fiber_cap (x : M) :
    integralZeroAugmentation
      (integralRelativeCohomologyCapToAbsolute
        IndexTheory.Index.ComplexLocalThomClass.puncturedPlane 2 0
        (integralRelativeCohomologyMap 2
          (DeterminantThomNormalization4.fiberInclusion C x)
          (DeterminantThomNormalization4.fiberInclusion_punctured C x)
          (positiveDeterminantThomClass C)) positiveGenerator) = 1 := by
  rw [positiveDeterminantThomClass_fiber]
  exact positiveThomClass_cap_positiveGenerator

end SpinCIndexProPositiveDeterminantClass
