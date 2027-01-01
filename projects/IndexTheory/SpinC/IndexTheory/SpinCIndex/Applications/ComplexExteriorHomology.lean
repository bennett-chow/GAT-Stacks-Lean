import IndexTheory.SpinCIndex.Applications.RealRelativeHomotopyComparison
import IndexTheory.SpinCIndex.Applications.OpenExteriorRelativeCohomology
import IndexTheory.SpinCIndex.Applications.SmoothRealRelativeHomology
import IndexTheory.SpinCIndex.Applications.ComplexThomTestSimplex
import IndexTheory.DeRham.SmoothLocalHomologyDim

/-!
# Actual real relative homology of the complex exterior pair

The radial homotopy equivalence supplies the subspace comparison. The actual
relative real singular map is then bijective by the exact sequence of a pair.
Existing smooth/continuous comparisons transport the known punctured-plane
homology calculation. This gives real dimension one in degree two without
assuming integral-to-real uniqueness or treating coefficient change as onto.
-/

noncomputable section
open CategoryTheory TopologicalSpace Set DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ComplexExteriorHomology
open IndexTheory.DeRham SingularRealRelativeHomology RealRelativeHomotopyComparison
open SmoothRealRelativeHomology PuncturedExteriorHomotopy

/-- The actual forward pair map of real singular homology is bijective in every degree. -/
theorem relativeReal_exterior_to_puncture_bijective (n : ℕ) :
    Function.Bijective (relativeRealHomologyMap n (ContinuousMap.id ℂ)
      (OpenExteriorRelativeCohomology.exterior_mapsTo_puncture 2 (by norm_num))) := by
  apply relativeRealHomologyMap_bijective_of_absolute_and_subspace
  · intro k
    rw [realHomologyMap_id]
    exact Function.bijective_id
  · intro k
    exact (realHomologyHomotopyEquiv k
      (exteriorEquivPunctured (E := ℂ) 2 (by norm_num))).bijective

/-- An equivalence built from actual smooth/continuous comparisons and the forward pair map. -/
def exteriorHomologyEquivPuncture (n : ℕ) :
    relHomology 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) n ≃ₗ[ℝ]
      relHomology 𝓘(ℝ, ℂ) ℂ (puncturedSpace ℂ : Set ℂ) n :=
  (LinearEquiv.ofBijective
    (HomologicalComplex.homologyMap
      (smoothToRealRelativeChainMap 𝓘(ℝ, ℂ) ComplexCutoffRelativeClass.exterior) n).hom
    (smoothToRealRelativeHomology_bijective 𝓘(ℝ, ℂ) ComplexCutoffRelativeClass.exterior n)).trans
      ((LinearEquiv.ofBijective
        (relativeRealHomologyMap n (ContinuousMap.id ℂ)
          (OpenExteriorRelativeCohomology.exterior_mapsTo_puncture 2 (by norm_num)))
        (relativeReal_exterior_to_puncture_bijective n)).trans
          (LinearEquiv.ofBijective
            (HomologicalComplex.homologyMap
              (smoothToRealRelativeChainMap 𝓘(ℝ, ℂ) (puncturedSpace ℂ)) n).hom
            (smoothToRealRelativeHomology_bijective 𝓘(ℝ, ℂ) (puncturedSpace ℂ) n)).symm)

theorem exteriorHomology_finiteDimensional (n : ℕ) :
    FiniteDimensional ℝ
      (relHomology 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) n) := by
  have := (relHomology_puncturedSpace (E := ℂ) (m := 1) (by simpa using Module.finrank_eq_card_basis Complex.orthonormalBasisOneI.toBasis) n).1
  exact Module.Finite.of_injective (exteriorHomologyEquivPuncture n).toLinearMap
    (exteriorHomologyEquivPuncture n).injective

theorem exteriorHomology_finrank (n : ℕ) :
    Module.finrank ℝ
      (relHomology 𝓘(ℝ, ℂ) ℂ (ComplexCutoffRelativeClass.exterior : Set ℂ) n) =
      if n = 2 then 1 else 0 := by
  rw [(exteriorHomologyEquivPuncture n).finrank_eq]
  exact (relHomology_puncturedSpace (E := ℂ) (m := 1) (by simpa using Module.finrank_eq_card_basis Complex.orthonormalBasisOneI.toBasis) n).2

end IndexTheory.SpinCIndex.ComplexExteriorHomology
