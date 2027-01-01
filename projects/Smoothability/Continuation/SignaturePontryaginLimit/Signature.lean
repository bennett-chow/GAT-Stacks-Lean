import Continuation.SignaturePontryaginLimit.UnitColumns
import Continuation.SignatureHeatColumnComparison.Diagonal

/-! The integral intersection signature equals one third of the signed Pontryagin integral. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory IndexTheory.Analysis
open IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff
namespace Smoothability
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]

/-- In the chosen tangent orientation the original integral intersection signature is
one third of the integral of the original first Pontryagin form. -/
theorem intersectionSignature_eq_third_integral_pontryaginForm
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4) :
    (intersectionSignature (tangentOrientedIntegralClass o)
      (tangentOrientedIntegralClass_isFundamental o) : ℝ) =
      (1 / 3 : ℝ) * integralTopForm g o (pontryaginForm g o) :=
  intersectionSignature_eq_third_pontryagin_of_unit_columns g o
    (exists_uniform_diagonal_unit_column_bound g o)

end Smoothability
