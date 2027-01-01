import Continuation.SpinCCompatibility.DeterminantHomotopy
import Continuation.SpinCCompatibility.Topology.RelativeIntegralVanishing

/-! # Actual determinant zero-section pullback vanishes for every relative integral class -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
open IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry.Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Every actual relative integral class has zero pullback
along the literal determinant zero section.
This does not choose a Thom class or assert an unimported named Chern-class formula. -/
theorem determinant_zeroSection_relative_pullback_zero (n : ℕ)
    (τ : integralRelativeCohomology n
      (DeterminantIntegralClass4.puncturedDeterminant (spinCCocycle c))) :
    integralSingularCohomologyMap n (DeterminantIntegralClass4.zeroSection (spinCCocycle c))
      (integralRelativeToAbsoluteCohomology n
        (DeterminantIntegralClass4.puncturedDeterminant (spinCCocycle c)) τ) = 0 := by
  exact integralRelativeToAbsolute_pullback_zero_of_homotopic n
    (DeterminantIntegralClass4.puncturedDeterminant (spinCCocycle c))
    (DeterminantIntegralClass4.zeroSection (spinCCocycle c)) (determinantPuncturedUnit c)
    ⟨determinantZeroUnitHomotopy c⟩ τ

end Smoothability.SpinSpinCCompatibility
