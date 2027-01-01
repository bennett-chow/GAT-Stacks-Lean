import IndexTheory.SpinCIndex.Applications.IntegralRealSingularComparison
import IndexTheory.DeRham.SingularSignatureTheorem

/-!
# Natural real coefficient comparison on the supplied four-manifold

Compose the actual integral-to-real singular coefficient map with Ayush's
existing restriction of continuous cochains to smooth simplices. The
representative theorem retains that original restriction. The compact
four-dimensional specialization uses the SAME supplied integral fundamental
class only to discharge integral H1/H2 finite generation; its forward map
is independent of the class. The final equivalence to de Rham cohomology
uses Ayush's actual integration isomorphism.

No Chern class, product/pairing compatibility, integration against a supplied
integral fundamental class, orientation-sign calibration, or index formula
is inferred from this coefficient equivalence. The broader orientation-free
finite-type comparison is a separate contract, not silently narrowed here.
-/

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

section FiniteGeneration
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [Module.Finite ℤ (integralSingularHomology 1 M)]
    [Module.Finite ℤ (integralSingularHomology 2 M)]

/-- Finite integral H1/H2 and the existing smooth comparison give bijectivity. -/
theorem integralRealSmoothMap_bijective :
    Function.Bijective (integralRealSmoothMap (M := M) I) :=
  (singularToSmoothCohomology_bijective 2
    (smoothToSingularHomologyMap_bijective_of_compactSpace I 2)).comp
      IntegralRealSingularComparison.integralRealSingularMap_bijective

/-- The coefficient equivalence with explicit finite-generation assumptions. -/
def integralRealSmoothEquiv : ℝ ⊗[ℤ] IntegralH2 M ≃ₗ[ℝ] smoothSingularCohomology I M 2 :=
  LinearEquiv.ofBijective (integralRealSmoothMap I) (integralRealSmoothMap_bijective I)
end FiniteGeneration

section Four
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)

include u hu in
/-- The supplied four-dimensional class discharges the finiteness inputs. -/
theorem integralRealSmoothMap_bijective4 :
    Function.Bijective (integralRealSmoothMap (M := M) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) :=
  (singularToSmoothCohomology_bijective 2
    (smoothToSingularHomologyMap_bijective_of_compactSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 2)).comp
      (IntegralRealSingularComparison.integralRealSingularMap_bijective4 u hu)

/-- Natural real coefficient comparison for the same supplied four-manifold. -/
def integralRealSmoothEquiv4 :
    ℝ ⊗[ℤ] IntegralH2 M ≃ₗ[ℝ] smoothSingularCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 2 :=
  LinearEquiv.ofBijective (integralRealSmoothMap _) (integralRealSmoothMap_bijective4 u hu)

/-- The forward map is independent of the supplied fundamental class. -/
theorem integralRealSmoothEquiv4_apply (a : ℝ ⊗[ℤ] IntegralH2 M) :
    integralRealSmoothEquiv4 u hu a = integralRealSmoothMap _ a := rfl
/-- The actual coefficient comparison with de Rham cohomology. -/
def integralRealDeRhamEquiv4 :
    ℝ ⊗[ℤ] IntegralH2 M ≃ₗ[ℝ]
      DifferentialGeometry.DifferentialForm.deRhamCohomology
        (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := M) 2 :=
  (integralRealSmoothEquiv4 u hu).trans (deRhamEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 2).symm

/-- Integration of the de Rham comparison is the original smooth coefficient map. -/
theorem deRhamHom_integralRealDeRhamEquiv4 (a : ℝ ⊗[ℤ] IntegralH2 M) :
    deRhamHom 2 (integralRealDeRhamEquiv4 u hu a) = integralRealSmoothMap _ a := by
  change deRhamEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 2
    ((deRhamEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 2).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl
end Four

end IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
