import Continuation.SignaturePontryaginLimit.All

/-! The signed Pontryagin integral is independent of the choice of smooth Riemannian metric. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory IndexTheory.Analysis
open IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff
namespace Smoothability
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]


example (g h : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4) :
    integralTopForm g o (pontryaginForm g o) = integralTopForm h o (pontryaginForm h o) := by
  have hg := intersectionSignature_eq_third_integral_pontryaginForm g o
  have hh := intersectionSignature_eq_third_integral_pontryaginForm h o
  linarith

end Smoothability
