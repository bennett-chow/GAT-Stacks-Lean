import Continuation.SignaturePontryaginLimit.Normalize
import Continuation.SignaturePontryaginLimit.Limit

/-! Intersection signature and the original signed Pontryagin integral from the native
  column estimate. -/
noncomputable section
open Manifold DifferentialGeometry IndexTheory IndexTheory.Analysis
open IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace Smoothability
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I₄ x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I₄ x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I₄ x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I₄ x))).finiteDimensional_of_finite

/-- It suffices to bound the true order-six diagonal column error by C t in the original
ordered fiber norm for input covectors in its unit ball, uniformly over centers. -/
theorem intersectionSignature_eq_third_pontryagin_of_unit_columns
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (h : ∃ A ≥ 0, ∀ (p : M) (a : TangentSpace I₄ p [⋀^Fin 2]→L[ℝ] ℝ),
      (twoFormMetricData g p).inner a a ≤ 1 → ∀ (t : ℝ) (ht : 0 < t), t < 1 →
      let z := twoFormHeatDiagonalColumnError g o p t ht a
      (twoFormMetricData g p).inner z z ≤ (A * t) ^ 2) :
    (intersectionSignature (tangentOrientedIntegralClass o)
      (tangentOrientedIntegralClass_isFundamental o) : ℝ) =
      (1 / 3 : ℝ) * integralTopForm g o (pontryaginForm g o) := by
  obtain ⟨A, hA, h⟩ := h
  exact intersectionSignature_eq_third_pontryagin_of_uniform_starTrace g o
    (exists_uniform_starTrace_error_of_unit_columns g o A hA h)

end Smoothability
