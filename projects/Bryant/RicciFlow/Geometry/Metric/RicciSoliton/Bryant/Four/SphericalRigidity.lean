/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Uniqueness
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Rotations.SphericalEnd

/-! # Bryant uniqueness from the spherical-end and positive-mass inputs

Both source categories use the constructed normalized four-dimensional Bryant
soliton and the harmonic fields on the chart supplied by the end theorem.
-/

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- A smooth spherical-cylinder model is the normalized Bryant soliton up to scale,
given the spherical-end geometry and smooth positive mass rigidity. -/
theorem SmoothCylindricalModel.isNormalizedBryant_of_sphericalEnd (H : SmoothCylindricalModel g f)
    (G : SmoothSphericalEndInput g f) (hmass : SmoothPositiveMassRigidity M) :
    IsBryantUpToScale normalizedBryantModel g f :=
  H.isNormalizedBryantUpToScale G (smoothLawInput_of_sphericalEnd G) hmass

end BryantBlueprint
namespace BryantOrbifold
open BryantBlueprint
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The isolated-orbifold version uses the spherical-end geometry and the
orbifold positive mass theorem, including its equality case. -/
theorem CylindricalModel.isNormalizedBryant_of_sphericalEnd (H : CylindricalModel g f)
    (G : SphericalEndInput g f) (hmass : PositiveMassTheorem X) :
    IsBryantUpToScale normalizedBryantModel g f :=
  H.isNormalizedBryantUpToScale G (lawSourceInput_of_sphericalEnd G) hmass

end BryantOrbifold
