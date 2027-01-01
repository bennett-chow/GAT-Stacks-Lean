import IndexTheory.SpinCIndex.Applications.IntegralRealHomology
import IndexTheory.DeRham.SmoothContinuousComparison
import IndexTheory.DeRham.SingularToSmoothCohomology

/-!
# The natural smooth real image of the supplied integral homology class

Use the actual integer-to-real coefficient map and the inverse of the existing
smooth-to-continuous homology equivalence. Every supplied class is retained:
the recovery equation fixes its real image, and the map is natural under
smooth maps. No fundamental class, orientation or integration calibration is
assumed or constructed.
-/

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology IndexTheory.DeRham
namespace IndexTheory.SpinCIndex.IntegralRealSmoothHomology

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

/-- The inverse of the actual smooth-to-continuous homology comparison. -/
def continuousToSmoothHomology (n : ℕ) :
    (ssetChains (TopCat.toSSet.obj (TopCat.of M))).homology n ≃ₗ[ℝ]
      smoothSingularHomology I M n :=
  (LinearEquiv.ofBijective (smoothToSingularHomologyMap (I := I) (M := M) n)
    (smoothToSingularHomologyMap_bijective_of_compactSpace I n)).symm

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
    (smoothToSingularHomologyMap_bijective_of_compactSpace I n)).apply_symm_apply _

/-- The image is characterized uniquely by its original coefficient-changed class. -/
theorem eq_integralRealSmoothHomology_iff (n : ℕ) (u : integralSingularHomology n M)
    (v : smoothSingularHomology I M n) :
    v = integralRealSmoothHomology I n u ↔
      smoothToSingularHomologyMap n v = IntegralRealHomology.coefficientHomology n u := by
  rw [← integralRealSmoothHomology_recovery I n u]
  exact (smoothToSingularHomologyMap_bijective_of_compactSpace I n).injective.eq_iff.symm

/-- The actual integral cycle determines the continuous representative of its smooth image. -/
theorem integralRealSmoothHomology_class (n : ℕ)
    (c : LinearMap.ker ((integralSingularChains M).sc n).g.hom) :
    smoothToSingularHomologyMap n
      (integralRealSmoothHomology I n (moduleHomologyClass ((integralSingularChains M).sc n) c)) =
      moduleHomologyClass ((ssetChains (TopCat.toSSet.obj (TopCat.of M))).sc n)
        (IntegralRealHomology.coefficientCycle n c) := by
  erw [integralRealSmoothHomology_recovery, IntegralRealHomology.coefficientHomology_class]

/-- Naturality retains the original continuous homology map and the actual smooth pushforward. -/
theorem integralRealSmoothHomology_natural
    {F G N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    (J : ModelWithCorners ℝ F G) [J.Boundaryless] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [CompactSpace N]
    (f : M → N) (hf : ContMDiff I J ∞ f) (n : ℕ) (u : integralSingularHomology n M) :
    smoothHomologyMap f hf n (integralRealSmoothHomology I n u) =
      integralRealSmoothHomology J n
        (integralSingularHomologyMap n (⟨f, hf.continuous⟩ : C(M, N)) u) := by
  apply (smoothToSingularHomologyMap_bijective_of_compactSpace (M := N) J n).injective
  rw [smoothToSingularHomologyMap_natural, integralRealSmoothHomology_recovery,
    integralRealSmoothHomology_recovery]
  exact (IntegralRealHomology.coefficientHomology_natural n
    (⟨f, hf.continuous⟩ : C(M, N)) u).symm

/-- Actual Kronecker evaluation commutes with this supplied-class image. -/
theorem integralRealSmoothHomology_kronecker (n : ℕ) (u : integralSingularHomology n M)
    (a : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) n) :
    kroneckerPairing I M n (singularToSmoothCohomology I M n a)
      (integralRealSmoothHomology I n u) =
      ssetKroneckerPairing _ n a (IntegralRealHomology.coefficientHomology n u) := by
  rw [kroneckerPairing_singularToSmoothCohomology, integralRealSmoothHomology_recovery]

end IndexTheory.SpinCIndex.IntegralRealSmoothHomology
