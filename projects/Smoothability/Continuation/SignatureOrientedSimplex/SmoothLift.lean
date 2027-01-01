import Continuation.SignatureSmoothCupComparison.FourClass
import Continuation.SignatureRealCup.Homology

/-! The smooth lift of the same integral singular class after real coefficient change. -/
noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology IndexTheory.DeRham
namespace IndexTheory.SpinCIndex.IntegralRealSmoothHomology

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The inverse of the actual smooth-to-continuous homology comparison. -/
def continuousToSmoothHomology (n : ℕ) :
    (ssetChains (TopCat.toSSet.obj (TopCat.of M))).homology n ≃ₗ[ℝ]
      smoothSingularHomology I M n :=
  (LinearEquiv.ofBijective (smoothToSingularHomologyMap (I := I) (M := M) n)
    (smoothToSingularHomologyMap_bijective I M n)).symm

/-- Actual coefficient change followed by the inverse smooth comparison. -/
def integralRealSmoothHomology (n : ℕ) :
    integralSingularHomology n M →ₗ[ℤ] smoothSingularHomology I M n :=
  ((continuousToSmoothHomology (M := M) I n).toLinearMap.restrictScalars ℤ).comp
    (IntegralRealHomology.coefficientHomology n)

/-- Forgetting smoothness recovers the coefficient change of the same supplied class. -/
theorem integralRealSmoothHomology_recovery (n : ℕ) (u : integralSingularHomology n M) :
    smoothToSingularHomologyMap n (integralRealSmoothHomology I n u) =
      IntegralRealHomology.coefficientHomology n u :=
  (LinearEquiv.ofBijective (smoothToSingularHomologyMap (I := I) (M := M) n)
    (smoothToSingularHomologyMap_bijective I M n)).apply_symm_apply _

end IndexTheory.SpinCIndex.IntegralRealSmoothHomology
