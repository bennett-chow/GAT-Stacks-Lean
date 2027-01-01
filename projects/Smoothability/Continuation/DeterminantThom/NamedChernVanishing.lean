import Continuation.DeterminantThom.Calibration.ChernClass4
import Continuation.SpinCCompatibility.DeterminantIntegralVanishing

/-! # The original named integral determinant Chern class vanishes on a tangent Spin lift

The classes below are the original Thom/zero-section definitions. Their vanishing follows
from the genuine zero-to-unit homotopy in the actual determinant bundle.
-/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
open IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry.Topology

namespace Smoothability.SpinSpinCCompatibility

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Vanishing of the original uncalibrated Thom/zero-section class. -/
theorem determinant_firstChernClass_eq_zero :
    DeterminantIntegralClass4.firstChernClass (spinCCocycle c) = 0 :=
  determinant_zeroSection_relative_pullback_zero c 2
    (DeterminantIntegralClass4.thomClass (spinCCocycle c))

/-- Vanishing of the original calibrated class, with its actual model-simplex sign. -/
theorem determinant_positiveDeterminantClass_eq_zero :
    SpinCIndexProPositiveDeterminantClass.positiveDeterminantClass (spinCCocycle c) = 0 :=
  determinant_zeroSection_relative_pullback_zero c 2
    (SpinCIndexProPositiveDeterminantClass.positiveDeterminantThomClass (spinCCocycle c))

/-- The original public integral first Chern class of the Spin-induced determinant line is zero. -/
theorem determinantFirstChernClass_eq_zero :
    IndexTheory.SpinCIndex.determinantFirstChernClass (spinCCocycle c) = 0 :=
  determinant_positiveDeterminantClass_eq_zero c

end Smoothability.SpinSpinCCompatibility
