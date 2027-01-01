import Continuation.SignatureIntrinsicDensity.Density

/-! # The actual radial coefficient equals the intrinsic signature density -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open ContinuousAlternatingMap
open scoped Manifold BigOperators ContDiff
namespace IndexTheory
open CurvatureCoordinates4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedSpace x

/-- The Gaussian-normalized second radial coefficient is the globally defined
intrinsic curvature density, in every positive orthonormal tangent basis.
This is a coefficient identity and does not assert the analytic remainder. -/
theorem radialHeatSecondSection_hodgeStar_trace_eq_metricSignatureDensity4
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    (1 / (4 * Real.pi) ^ 2) *
      (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
        (radialHeatSecondSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
        ![b (pairLeft i), b (pairRight i)]) = metricSignatureDensity4 g o p :=
  (radialHeatSecondSection_hodgeStar_trace_gaussian_normalization g o p b hON hpos).trans
    (metricSignatureDensity4_eq_weyl_norm g o p b hON hpos).symm

end IndexTheory
