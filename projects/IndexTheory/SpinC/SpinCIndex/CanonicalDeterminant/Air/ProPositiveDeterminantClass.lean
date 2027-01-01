import SpinCIndex.CanonicalDeterminant.Air.ProComplexCalibrationCanonical
import SpinCIndex.CanonicalDeterminant.SpinCDeterminantThomNormalization4
import SpinCIndex.CanonicalDeterminant.SpinCDeterminantIntegralRefinement4

/-! Disjoint calibration adapter for the original determinant total-space pair.
The sign is determined by the actual standard complex-coordinate simplex,
independently of any connection, fundamental class or index. The unsquared
curvature image is not asserted here. -/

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

/-- The signed class retains invariance under actual owner cover refinement. -/
theorem positiveDeterminantClass_refinement {κ : Type*}
    (R : CocycleRefinement4.CoverRefinement C κ) :
    positiveDeterminantClass R.cocycle = positiveDeterminantClass C := by
  rw [positiveDeterminantClass_eq_signed, positiveDeterminantClass_eq_signed,
    DeterminantIntegralRefinement4.firstChernClass_refinement]

end SpinCIndexProPositiveDeterminantClass
