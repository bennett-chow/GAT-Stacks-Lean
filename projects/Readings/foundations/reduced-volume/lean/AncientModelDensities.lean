/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalKappaGap

/-!
# The cylinder, the spherical exception and reduced volume

The diagonal quotient has exactly half the normalized shrinker mass of its
two-sheeted cover. A single measurement below the quotient's mass detects a
shrinking spherical space form among three-dimensional ancient κ-solutions.
-/

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn KappaSolutions
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace RicciFlow.ReducedVolume

local notation "CylI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Weighted mass upstairs is exactly twice the weighted mass downstairs for
the round cylinder with the antipodal and reflection actions combined. -/
theorem cylinder_mass_eq_twice_diagonal_quotient :
    normalizedShrinkerMass (I := CylI) (M := S2 × ℝ) roundThreeCylinderShrinkerMetric
        (fun x : S2 × ℝ => roundThreeCylinderShrinkerPotential x) =
      2 * normalizedShrinkerMass (I := CylI) (M := KappaSolutions.CylinderDiagonalQuotient)
          cylinderDiagonalQuotientMetric
          (fun y : KappaSolutions.CylinderDiagonalQuotient =>
            cylinderDiagonalQuotientPotential y) := by
  rw [normalizedShrinkerMass_roundThreeCylinderShrinker,
    normalizedShrinkerMass_cylinderDiagonalQuotient, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

/-- At one chosen terminal time, one pole and one backward duration suffice
to recognize the shrinking spherical exception. -/
theorem sphericalSpaceForm_of_reducedVolume_lt_quotient
    (F : PointedFlowData I3 ancientTimeInterval) {κ : ℝ} (hF : IsAncientKappaSolution κ F)
    (p : F.M) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : intrinsicReducedVolume F.S 0 p τ < ENNReal.ofReal (Real.exp (-1))) :
    IsShrinkingSphericalSpaceFormFlow F := by
  by_contra hnotround
  have hlarge := ancientKappaThree_reducedVolume_lower F hF
    (by simp [ThreeSpace]) hnotround p hτ
  exact (not_le_of_gt hsmall) hlarge

end RicciFlow.ReducedVolume
