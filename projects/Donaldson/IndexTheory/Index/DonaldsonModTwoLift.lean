import IndexTheory.Index.ModTwoCocycleLifting
import IndexTheory.Index.DonaldsonCohomologyVanishing

/-!
# Integral lifts of actual mod-two two-cocycles under the Donaldson hypotheses

The coefficient reduction and both differentials use the original singular
chain groups. The new cochain is a closed integral lift of the supplied mod-two
cocycle. No tangent w₂ cocycle, first Chern class, line-bundle classification,
or spin-c lifting-obstruction theorem is supplied by this module.

This downstream module stays outside the common index aggregate.
-/

noncomputable section
open IndexTheory.Donaldson DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace IndexTheory.Index

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- With the supplied actual fundamental class, any actual mod-two two-cocycle
has an actual closed integral lift. -/
theorem exists_integralTwoCocycle_lift_of_fundamentalClass4
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (phi : modTwoSingularCochain 2 M)
    (hphi : modTwoSingularCoboundary M 2 3 phi = 0) :
    ∃ psi : integralSingularCochain 2 M,
      integralSingularCoboundary M 2 3 psi = 0 ∧ reduceModTwoCochain 2 M psi = phi :=
  exists_integralTwoCocycle_lift (integralH3_subsingleton_of_fundamentalClass4 u hu) phi hphi

/-- The original target's hypotheses discharge H³ vanishing and require no
additional geometric data for integral lifting of a supplied mod-two cocycle. -/
theorem exists_integralTwoCocycle_lift_on_donaldsonManifold
    [IsManifold 𝓘(ℝ, Model4) ∞ M]
    (phi : modTwoSingularCochain 2 M)
    (hphi : modTwoSingularCoboundary M 2 3 phi = 0) :
    ∃ psi : integralSingularCochain 2 M,
      integralSingularCoboundary M 2 3 psi = 0 ∧ reduceModTwoCochain 2 M psi = phi :=
  exists_integralTwoCocycle_lift (integralH3_subsingleton (M := M)) phi hphi

end IndexTheory.Index
