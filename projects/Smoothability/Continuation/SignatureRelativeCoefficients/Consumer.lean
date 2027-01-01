import Continuation.SignatureRelativeCoefficients.All
import Continuation.SignatureTangentOrientation.Reversal

/-! Coefficient change commutes with restriction of the selected four-class at every point. -/
noncomputable section
open Smoothability DifferentialGeometry DifferentialGeometry.Topology IndexTheory.Donaldson
open IndexTheory.SpinCIndex IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open IndexTheory.SpinCIndex.SingularRealRelativeHomology
open IndexTheory.SpinCIndex.IntegralRealRelativeHomology
open scoped Manifold ContDiff
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Model4 M]
  [IsManifold 𝓘(ℝ, Model4) ∞ M] [CompactSpace M]

example (o : ManifoldOrientation 𝓘(ℝ, Model4) M 4) (x : M) :
    coefficientRelativeHomology 4 ({x}ᶜ : Set M)
        (integralAbsoluteToRelative 4 ({x}ᶜ : Set M) (tangentOrientedIntegralClass o)) =
      realAbsoluteToRelative 4 ({x}ᶜ : Set M)
        (IntegralRealHomology.coefficientHomology 4 (tangentOrientedIntegralClass o)) :=
  coefficientRelativeHomology_absolute _ _ _
