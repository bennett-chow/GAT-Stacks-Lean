/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.CompleteMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothUniqueness
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.SphericalRigidity

/-! # Spherical-cylinder rigidity with the constructed four-dimensional Bryant model

Both uniqueness results compare with the same fixed normalized metric. Their
three remaining geometric inputs are the spherical end, Law's linear estimates,
and positive mass rigidity in the appropriate category. -/

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Smooth spherical-cylinder rigidity relative to the constructed Bryant soliton. -/
theorem SmoothCylindricalModel.isNormalizedBryantUpToScale (H : SmoothCylindricalModel g f)
    (hend : SmoothSphericalEndInput g f) (hLaw : SmoothLawInput hend)
    (hmass : SmoothPositiveMassRigidity M) : IsBryantUpToScale normalizedBryantModel g f :=
  H.bryant normalizedBryantModel hend hLaw hmass

end BryantBlueprint

namespace BryantOrbifold
open BryantBlueprint
variable {X : Type*} [MetricSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}

/-- Orbifold spherical-cylinder rigidity relative to the same constructed soliton. -/
theorem CylindricalModel.isNormalizedBryantUpToScale (H : CylindricalModel g f)
    (hG : SphericalEndInput g f) (hL : LawSourceInput hG) (hPM : PositiveMassTheorem X) :
    IsBryantUpToScale normalizedBryantModel g f :=
  H.isBryantUpToScale normalizedBryantModel hG hL hPM

end BryantOrbifold
