import Continuation.SignatureTangentOrientation.All
import Continuation.SignatureSmoothCupComparison.Inertia

/-! The original signed intersection invariant changes sign under tangent-orientation reversal. -/
noncomputable section
open Smoothability DifferentialGeometry DifferentialGeometry.Topology IndexTheory.Donaldson
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Model4 M]
  [IsManifold 𝓘(ℝ, Model4) ∞ M] [CompactSpace M] [SimplyConnectedSpace M]

example (o : ManifoldOrientation 𝓘(ℝ, Model4) M 4) :
    intersectionSignature (tangentOrientedIntegralClass o.opposite)
        (tangentOrientedIntegralClass_isFundamental o.opposite) =
      -intersectionSignature (tangentOrientedIntegralClass o)
        (tangentOrientedIntegralClass_isFundamental o) := by
  have h := intersectionSignature_neg (tangentOrientedIntegralClass o)
    (tangentOrientedIntegralClass_isFundamental o)
  simpa only [tangentOrientedIntegralClass_opposite] using! h
