import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCochains
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainHomotopy

/-! # Relative integral classes restrict to zero and vanish along homotopic factorizations -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DifferentialGeometry.Topology
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The original relative-to-absolute class restricts to zero on the actual subspace. -/
theorem integralRelativeToAbsolute_restrict_zero (n : ℕ) (A : Set X)
    (τ : integralRelativeCohomology n A) :
    integralSingularCohomologyMap n (singularSubspaceInclusion A)
      (integralRelativeToAbsoluteCohomology n A τ) = 0 := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (integralRelativeCochainInclusion_comp A)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_zero] at h
  exact congrArg (fun f : (integralRelativeCochains A).homology n ⟶
    (integralSingularCochains A).homology n => f τ) h

/-- A map homotopic to one factoring through the actual subspace kills every relative class. -/
theorem integralRelativeToAbsolute_pullback_zero_of_homotopic (n : ℕ) (A : Set X)
    (f : C(Y, X)) (g : C(Y, A))
    (h : f.Homotopic ((singularSubspaceInclusion A).comp g))
    (τ : integralRelativeCohomology n A) :
    integralSingularCohomologyMap n f (integralRelativeToAbsoluteCohomology n A τ) = 0 := by
  rw [integralSingularCohomologyMap_eq_of_homotopic h n,
    integralSingularCohomologyMap_comp]
  change integralSingularCohomologyMap n g
    (integralSingularCohomologyMap n (singularSubspaceInclusion A)
      (integralRelativeToAbsoluteCohomology n A τ)) = 0
  rw [integralRelativeToAbsolute_restrict_zero, map_zero]

end DifferentialGeometry.Topology
