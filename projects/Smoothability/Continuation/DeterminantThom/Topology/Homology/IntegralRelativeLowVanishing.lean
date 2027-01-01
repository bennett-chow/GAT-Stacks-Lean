/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralZeroCohomologyPaths
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainHomotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCohomologyVanishing

/-! # IntegralRelativeLowVanishing
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralRelativeLowVanishing
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
universe u
variable {X : Type u} [TopologicalSpace X] (A : Set X) (r : C(X, A))

/-- An actual homotopy right inverse of the subspace inclusion makes its
original cohomology pullback injective in every degree. -/
theorem restriction_injective
    (h : ((singularSubspaceInclusion A).comp r).Homotopic (ContinuousMap.id X)) (n : ℕ) :
    Function.Injective (integralSingularCohomologyMap n (singularSubspaceInclusion A)) := by
  have hcomp := integralSingularCohomologyMap_eq_of_homotopic h n
  rw [integralSingularCohomologyMap_comp, integralSingularCohomologyMap_id] at hcomp
  intro α β hαβ
  have hh := congrArg (integralSingularCohomologyMap n r) hαβ
  change ((integralSingularCohomologyMap n r).comp
    (integralSingularCohomologyMap n (singularSubspaceInclusion A))) α =
    ((integralSingularCohomologyMap n r).comp
      (integralSingularCohomologyMap n (singularSubspaceInclusion A))) β at hh
  simpa only [hcomp, LinearMap.id_apply] using hh

/-- Pointwise paths inside the original subspace prove H⁰ surjectivity,
without a continuously chosen contraction inside that subspace. -/
theorem restriction_zero_surjective (h : ∀ a : A, Joined (r a.val) a) :
    Function.Surjective (integralSingularCohomologyMap 0 (singularSubspaceInclusion A)) := by
  have hcomp := IntegralZeroCohomologyPaths.map_eq_of_joined
    (r.comp (singularSubspaceInclusion A)) (ContinuousMap.id A) h
  rw [integralSingularCohomologyMap_comp, integralSingularCohomologyMap_id] at hcomp
  intro α
  refine ⟨integralSingularCohomologyMap 0 r α, ?_⟩
  exact LinearMap.congr_fun hcomp α

/-- The literal relative H⁰ and H¹ vanish under these two actual geometric
constructions. This is later applied to an arbitrary-base trivial line pair. -/
theorem zero_and_one
    (hwhole : ((singularSubspaceInclusion A).comp r).Homotopic (ContinuousMap.id X))
    (hsub : ∀ a : A, Joined (r a.val) a) :
    Subsingleton (integralRelativeCohomology 0 A) ∧
      Subsingleton (integralRelativeCohomology 1 A) := by
  have hzero (α : integralRelativeCohomology 0 A) : α = 0 := by
    apply integralRelativeToAbsoluteCohomology_zero_injective A
    apply restriction_injective A r hwhole 0
    rw [map_zero, map_zero]
    exact (integralRelativeCohomology_exact_absolute 0 A
      (integralRelativeToAbsoluteCohomology 0 A α)).mpr ⟨α, rfl⟩
  have hconnecting (β : integralSingularCohomology 0 A) :
      integralRelativeCohomologyConnecting 0 A β = 0 := by
    obtain ⟨γ, hγ⟩ := restriction_zero_surjective A r hsub β
    exact (integralRelativeCohomology_exact_subspace 0 A β).mpr ⟨γ, hγ⟩
  have hone (α : integralRelativeCohomology 1 A) : α = 0 := by
    have hα : integralRelativeToAbsoluteCohomology 1 A α = 0 := by
      apply restriction_injective A r hwhole 1
      rw [map_zero]
      exact (integralRelativeCohomology_exact_absolute 1 A
        (integralRelativeToAbsoluteCohomology 1 A α)).mpr ⟨α, rfl⟩
    obtain ⟨β, hβ⟩ := (integralRelativeCohomology_exact_relative 0 A α).mp hα
    rw [← hβ, hconnecting]
  exact ⟨⟨fun α β => (hzero α).trans (hzero β).symm⟩,
    ⟨fun α β => (hone α).trans (hone β).symm⟩⟩

end IndexTheory.Index.IntegralRelativeLowVanishing
