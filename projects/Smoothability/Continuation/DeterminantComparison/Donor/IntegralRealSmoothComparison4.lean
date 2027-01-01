import Continuation.DeterminantComparison.Donor.IntegralRealSingularComparison
import Continuation.DeterminantComparison.Topology.SingularToSmoothCohomology

/-! Exact original coefficient-map producer slices; source-only stage, not compiled. -/


noncomputable section
open CategoryTheory TensorProduct
open scoped Manifold ContDiff
open DifferentialGeometry.Topology IndexTheory.Donaldson IndexTheory.DeRham
namespace IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
universe u

section Maps
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The original coefficient map followed by actual restriction to smooth simplices. -/
def integralRealSmoothMap : ℝ ⊗[ℤ] IntegralH2 M →ₗ[ℝ] smoothSingularCohomology I M 2 :=
  (singularToSmoothCohomology I M 2).comp IntegralRealSingularComparison.integralRealSingularMap

/-- Every original integral cocycle maps to its actual restricted real cocycle. -/
theorem integralRealSmoothMap_class
    (φ : LinearMap.ker ((integralSingularCochains M).sc 2).g.hom) :
    integralRealSmoothMap I (1 ⊗ₜ[ℤ]
      moduleHomologyClass ((integralSingularCochains M).sc 2) φ) =
      smoothCocycleClass 2 (singularToSmoothCocycle I M 2
        (IntegralRealSingularComparison.realDualToSingularCocycle
          (IntegralRealCochainMap.realCoefficientCocycleTwo φ))) := by
  change singularToSmoothCohomology I M 2
    (IntegralRealSingularComparison.integralRealSingularMap _) = _
  erw [IntegralRealSingularComparison.integralRealSingularMap_class,
    singularToSmoothCohomology_ssetCocycleClass]
end Maps

end IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
