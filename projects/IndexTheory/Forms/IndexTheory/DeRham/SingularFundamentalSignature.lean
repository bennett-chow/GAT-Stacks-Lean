import IndexTheory.DeRham.SingularFundamentalClass
import IndexTheory.DeRham.SingularCupPairing
import DifferentialGeometry.Geometry.Metric.Construction.Existence

noncomputable section

open Manifold DifferentialGeometry CategoryTheory IndexTheory.Analysis
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
  (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)

theorem singularCupPairing_signature_eq_third_integral_pontryaginForm_of_isSingularFundamentalClass
    (μ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 4).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of M))
    (hμ : IsSingularFundamentalClass o μ) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (singularCupPairing μ)) : ℝ) -
      (sigNeg (LinearMap.BilinMap.toQuadraticMap (singularCupPairing μ)) : ℝ) =
      (1 / 3) * integralTopForm g o (pontryaginForm g o) := by
  rw [(isSingularFundamentalClass_iff_eq_deRhamTopFundamentalClass g o μ).mp hμ]
  exact singularCupPairing_deRhamTopFundamentalClass_signature g o

theorem singularCupPairing_nondegenerate_of_isSingularFundamentalClass
    {μ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 4).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of M)}
    (hμ : IsSingularFundamentalClass o μ) : (singularCupPairing μ).Nondegenerate := by
  obtain ⟨g⟩ := DifferentialGeometry.Geometry.nonempty_smoothRiemannianMetric
    (I := 𝓘(ℝ, Euclidean4)) (M := M)
  rw [(isSingularFundamentalClass_iff_eq_deRhamTopFundamentalClass g o μ).mp hμ]
  exact singularCupPairing_deRhamTopFundamentalClass_nondegenerate g o

end IndexTheory.DeRham
