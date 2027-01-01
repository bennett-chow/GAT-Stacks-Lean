import IndexTheory.SpinCIndex.Applications.RealZeroHomologyPaths
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Low-degree real relative homology from actual paths

The actual short exact sequence of real chains is used. A right homotopy
inverse of the subspace inclusion and pointwise paths in the subspace imply
relative H₀ = H₁ = 0. The paths need not form a continuous family.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology
namespace IndexTheory.SpinCIndex.RealRelativeLowVanishing
open SingularRealRelativeHomology RealRelativeHomotopyComparison RealZeroHomologyPaths
universe u
variable {X : Type u} [TopologicalSpace X] (A : Set X) (r : C(X, A))

theorem inclusion_surjective
    (h : ((singularSubspaceInclusion A).comp r).Homotopic (ContinuousMap.id X)) (n : ℕ) :
    Function.Surjective (realHomologyMap n (singularSubspaceInclusion A)) := by
  have hc := realHomologyMap_homotopic n h
  rw [realHomologyMap_comp, realHomologyMap_id] at hc
  intro a
  exact ⟨realHomologyMap n r a, LinearMap.congr_fun hc a⟩

theorem inclusion_zero_injective (h : ∀ a : A, Joined (r a.val) a) :
    Function.Injective (realHomologyMap 0 (singularSubspaceInclusion A)) := by
  have hc := realHomologyMap_zero_eq_of_joined
    (r.comp (singularSubspaceInclusion A)) (ContinuousMap.id A) h
  rw [realHomologyMap_comp, realHomologyMap_id] at hc
  intro a b hab
  have hh := congrArg (realHomologyMap 0 r) hab
  change ((realHomologyMap 0 r).comp
    (realHomologyMap 0 (singularSubspaceInclusion A))) a =
    ((realHomologyMap 0 r).comp
    (realHomologyMap 0 (singularSubspaceInclusion A))) b at hh
  simpa only [hc, LinearMap.id_apply] using hh

/-- Surjectivity of the actual degree-zero chain quotient descends to H₀. -/
theorem absoluteToRelative_zero_surjective :
    Function.Surjective (realAbsoluteToRelative 0 A) := by
  have := (relativeRealSequence_shortExact A).epi_g
  exact (ModuleCat.epi_iff_surjective _).mp
    (HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
      (relativeRealSequence A).g 0 (by intro j; simp))

/-- The two exact-sequence vanishings keep the actual real quotient-chain carrier. -/
theorem zero_and_one
    (hwhole : ((singularSubspaceInclusion A).comp r).Homotopic (ContinuousMap.id X))
    (hsub : ∀ a : A, Joined (r a.val) a) :
    Subsingleton (relativeRealHomology 0 A) ∧ Subsingleton (relativeRealHomology 1 A) := by
  have habs (n : ℕ) (a : (realChains X).homology n) : realAbsoluteToRelative n A a = 0 := by
    obtain ⟨b, hb⟩ := inclusion_surjective A r hwhole n a
    exact (relativeReal_exact_absolute n A a).mpr ⟨b, hb⟩
  have hz (a : relativeRealHomology 0 A) : a = 0 := by
    obtain ⟨b, rfl⟩ := absoluteToRelative_zero_surjective A a
    exact habs 0 b
  have ho (a : relativeRealHomology 1 A) : a = 0 := by
    have ha : relativeRealConnecting 0 A a = 0 := by
      apply inclusion_zero_injective A r hsub
      rw [map_zero]
      exact (relativeReal_exact_subspace 0 A (relativeRealConnecting 0 A a)).mpr ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := (relativeReal_exact_relative 0 A a).mp ha
    rw [← hb, habs]
  exact ⟨⟨fun a b => (hz a).trans (hz b).symm⟩, ⟨fun a b => (ho a).trans (ho b).symm⟩⟩

end IndexTheory.SpinCIndex.RealRelativeLowVanishing
