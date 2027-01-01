import Continuation.DeterminantComparison.Donor.IntegralRealSmoothComparison4
import Continuation.DeterminantThom.NamedChernVanishing

/-! Consumer of the original coefficient map on the named integral determinant class. -/
noncomputable section
open scoped Manifold ContDiff TensorProduct
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open Smoothability Smoothability.SpinSpinCCompatibility

example {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover) :
    integralRealSmoothMap I
      ((1 : ℝ) ⊗ₜ[ℤ] IndexTheory.SpinCIndex.determinantFirstChernClass (spinCCocycle c)) = 0 := by
  rw [determinantFirstChernClass_eq_zero, TensorProduct.tmul_zero, map_zero]

