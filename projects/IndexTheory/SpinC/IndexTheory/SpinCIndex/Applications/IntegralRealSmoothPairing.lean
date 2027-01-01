import IndexTheory.SpinCIndex.Applications.IntegralRealCupPairing
import IndexTheory.SpinCIndex.Applications.IntegralRealSmoothHomology
import IndexTheory.SpinCIndex.Applications.IntegralRealSmoothComparison4

/-!
# The actual smooth real cup pairing of the supplied integral class

The original integer-to-real cohomology map and the natural smooth image of
the original homology class preserve the entire integral intersection pairing.
The statement applies to every integral class, before any fundamental-class
or integration hypothesis. Neither the integral classes nor the homology
class are replaced by chosen real representatives.
-/

noncomputable section
open CategoryTheory TensorProduct
open scoped Manifold ContDiff
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham
namespace IndexTheory.SpinCIndex.IntegralRealSmoothPairing

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

/-- Actual smooth cup evaluation agrees with the original double-cap form
on ALL integral pairs and EVERY supplied integral degree-four class. -/
theorem integralRealSmoothMap_cup_pairing
    (a b : IntegralH2 M) (u : integralSingularHomology 4 M) :
    kroneckerPairing I M 4
      (smoothCohomologyCup 2 2 4 rfl
        (IntegralRealSmoothComparison4.integralRealSmoothMap I (1 ⊗ₜ[ℤ] a))
        (IntegralRealSmoothComparison4.integralRealSmoothMap I (1 ⊗ₜ[ℤ] b)))
      (IntegralRealSmoothHomology.integralRealSmoothHomology I 4 u) =
        (intersectionForm u a b : ℝ) := by
  change kroneckerPairing I M 4
    (smoothCohomologyCup 2 2 4 rfl
      (singularToSmoothCohomology I M 2 _)
      (singularToSmoothCohomology I M 2 _)) _ = _
  rw [← singularToSmoothCohomology_cup,
    IntegralRealSmoothHomology.integralRealSmoothHomology_kronecker]
  exact IntegralRealCupPairing.integralRealSingularMap_cup_pairing a b u

end IndexTheory.SpinCIndex.IntegralRealSmoothPairing
