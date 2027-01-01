/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Stability
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.SourceRotations

/-! # Discharging strain stability in the source theorems

Theorem 3.2 of Law's revised paper follows on every smooth chart of the
normalized source. The outstanding field construction and estimate can
therefore be supplied directly for the six rotations. -/

noncomputable section
open BryantBlueprint Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature

namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)

/-- Only the six field witnesses remain to supply on the smooth source. -/
theorem smoothLawInput_of_rotations {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (G : SmoothSphericalEndInput g f)
    (hrot : ∀ (H : SmoothCylindricalModel g f) (p : M) (C : ℝ) (hC : 0 < C)
      (hp : ∀ y, f p ≤ f y) (he : ∀ y, hamiltonEnergy g f y = C),
      SixLawRotations (G.normalized H p C hC hp he).val) :
    SmoothLawInput G := fun H p C hC hp he =>
  ⟨lawStrainStability_of_steady (steady_scale_shift H.steady (f p) hC), hrot H p C hC hp he⟩

end BryantBlueprint

namespace BryantOrbifold

/-- The local analytic equation also holds on every uniformizer in the given
orbifold atlas; the remaining witnesses consist of global equivariant fields. -/
theorem lawSourceInput_of_rotations {X : Type*} [MetricSpace X] {A : Atlas X}
    {g : RiemannianMetric A} {f : SmoothFunction A} (G : SphericalEndInput g f)
    (hrot : ∀ (H : CylindricalModel g f), letI := H.limits.secondCountable
      ∀ (p : X) (C : ℝ) (hC : 0 < C) (hp : ∀ y, f p ≤ f y)
        (he : ∀ y, g.scalar y + g.energy f y = C),
      let E := G.normalized H p C hC hp he
      ∀ i j : Fin 4, i < j → Nonempty (LawRotation E.exterior E.chart
        (planeGenerator (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) :
    LawSourceInput G := by
  intro H
  let _ := H.limits.secondCountable
  intro p C hC hp he
  exact ⟨fun x => lawStrainStability_of_steady (steady_scale_shift (H.steady x) (f p) hC),
    hrot H p C hC hp he⟩

end BryantOrbifold
