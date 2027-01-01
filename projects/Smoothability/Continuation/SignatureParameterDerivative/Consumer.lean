import Continuation.SignatureParameterDerivative.All

/-! Reversing tangent orientation selects the negative integral class on every ball. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open IndexTheory.SpinCIndex.IntegralRealSmoothHomology
open scoped Manifold ContDiff
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "I" => 𝓘(ℝ, E)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace E M] [IsManifold I ∞ M]
example (o : ManifoldOrientation I M 4) :
    IsSmoothFundamentalClass o.opposite
      (integralRealSmoothHomology I 4 (-tangentOrientedIntegralClass o)) := by
  rw [← tangentOrientedIntegralClass_opposite]
  exact tangentOrientedIntegralClass_isSmoothFundamental o.opposite
