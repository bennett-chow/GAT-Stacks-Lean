/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Theorem
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.SphericalRigidity

/-! # The four-dimensional Bryant theorem with positive mass rigidity as its remaining input -/
noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry

namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- On a smooth singularity model the spherical-end and harmonic-field inputs
are obtained from the single metric-only spherical tangent. -/
theorem SmoothCylindricalModel.isNormalizedBryant_of_positiveMass (H : SmoothCylindricalModel g f)
    (hmass : SmoothPositiveMassRigidity M) : IsBryantUpToScale normalizedBryantModel g f :=
  H.isNormalizedBryant_of_sphericalEnd (smoothSphericalEndInput g f) hmass

end BryantBlueprint
namespace BryantOrbifold
open BryantBlueprint
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The same identification and scale use orbifold positive mass rigidity in the
isolated-orbifold formulation. -/
theorem CylindricalModel.isNormalizedBryant_of_positiveMass (H : CylindricalModel g f)
    (hmass : PositiveMassTheorem X) : IsBryantUpToScale normalizedBryantModel g f :=
  H.isNormalizedBryant_of_sphericalEnd H.sphericalEnd.some hmass

end BryantOrbifold
