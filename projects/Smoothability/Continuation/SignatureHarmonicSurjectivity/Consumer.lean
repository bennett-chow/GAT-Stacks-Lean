import Continuation.SignatureHarmonicSurjectivity.All

/-! Reversing the original tangent orientation reverses the completed harmonic trace. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm DifferentialGeometry.Topology
open IndexTheory IndexTheory.Analysis IndexTheory.DeRham IndexTheory.Donaldson Smoothability
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M]

example [SimplyConnectedSpace M] (g : SmoothRiemannianMetric I₄ M)
    (o : ManifoldOrientation I₄ M 4) :
    LinearMap.trace ℝ (hodgeLaplacianTwoFormL2 g).ker
      (metricHodgeStarHarmonicTwoFormL2 g o.opposite).toLinearEquiv.toLinearMap =
        -(LinearMap.trace ℝ (hodgeLaplacianTwoFormL2 g).ker
          (metricHodgeStarHarmonicTwoFormL2 g o).toLinearEquiv.toLinearMap) := by
  have hsign : intersectionSignature (tangentOrientedIntegralClass o.opposite)
      (tangentOrientedIntegralClass_isFundamental o.opposite) =
      -intersectionSignature (tangentOrientedIntegralClass o)
        (tangentOrientedIntegralClass_isFundamental o) := by
    simpa only [tangentOrientedIntegralClass_opposite] using!
      intersectionSignature_neg (tangentOrientedIntegralClass o)
        (tangentOrientedIntegralClass_isFundamental o)
  exact (intersectionSignature_eq_harmonicHodgeStarL2_trace g o.opposite).symm.trans
    ((show ((intersectionSignature (tangentOrientedIntegralClass o.opposite)
      (tangentOrientedIntegralClass_isFundamental o.opposite) : ℤ) : ℝ) =
        -((intersectionSignature (tangentOrientedIntegralClass o)
          (tangentOrientedIntegralClass_isFundamental o) : ℤ) : ℝ) by exact_mod_cast hsign).trans
      (congrArg Neg.neg (intersectionSignature_eq_harmonicHodgeStarL2_trace g o)))
