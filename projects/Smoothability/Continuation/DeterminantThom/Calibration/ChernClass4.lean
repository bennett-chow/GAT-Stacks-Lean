import Continuation.DeterminantThom.Calibration.PositiveDeterminantClass

/-! Original model-simplex and calibrated determinant-class producer. -/


noncomputable section
open Bundle Set Topology DifferentialGeometry
open scoped Manifold ContDiff TensorProduct
open IndexTheory.Index IndexTheory.Index.Spin4

namespace IndexTheory.SpinCIndex

section IntegralClass
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

/-- The independently defined positive integral first Chern class of the SAME
original determinant line. This is an abbreviation of the calibrated integral
Thom/zero-section construction, so no replacement class is introduced. -/
abbrev determinantFirstChernClass : DifferentialGeometry.Topology.integralSingularCohomology 2 M :=
  SpinCIndexProPositiveDeterminantClass.positiveDeterminantClass C

end IntegralClass
end IndexTheory.SpinCIndex
