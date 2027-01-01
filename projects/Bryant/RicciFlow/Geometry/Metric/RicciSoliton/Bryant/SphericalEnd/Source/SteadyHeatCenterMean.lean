/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScalarDichotomy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.KernelMeanCenters
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalHeatCenterEscape
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyQuadraticMoment

/-! # Two-sided location of every H-center by the smooth potential -/
noncomputable section
open Set Filter MeasureTheory Function Manifold Bamler Topology
open scoped ENNReal NNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantBlueprint
universe u v
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (Euc 4) X] [IsManifold I₄ ∞ X]
  [T3Space X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {g : SmoothRiemannianMetric I₄ X} {f : C^∞⟮I₄, X; ℝ⟯}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}

/-- A two-sided height estimate for every actual center and every nearby physical point.
The terminal pole and the earlier center may vary independently. -/
theorem SmoothCylindricalModel.abs_height_sub_drift_le (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {E : ℝ} (hE : 0 < E) (heq : ∀ x, hamiltonEnergy g f x = E)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : X) {H : ℝ≥0}
    (z : G.Slice (pastSliceTime t s))
    (hz : G.IsHCenter H (pastSliceTime t s) t s.property.le (e t q) z) (y : X) :
    let τ := (t : ℝ) - s
    |f y - (f q + E*τ)| ≤ Real.sqrt E *
      (dist (e (pastSliceTime t s) y) z + Real.sqrt ((H:ℝ)*τ)) := by
  let B : ℝ≥0 := ⟨Real.sqrt E,Real.sqrt_nonneg _⟩
  let a := pastSliceTime t s
  let : ConnectedSpace X := S.connected
  have hg (x : X) : normGradSqFun g f x ≤ (B:ℝ)^2 := by
    rw [show (B:ℝ)^2 = E from Real.sq_sqrt hE.le,← heq x]
    exact le_add_of_nonneg_left (S.scalar_nonneg x)
  have hlip : LipschitzWith B (f ∘ (e a).symm) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := steady_potential_dist_le_in_coordinates (Real.sqrt_pos.mpr hE) hg he.distance a
      ((e a).symm x) ((e a).symm y)
    rw [Real.dist_eq]
    change |f ((e a).symm x)-f ((e a).symm y)| ≤ Real.sqrt E * dist x y
    simpa only [Homeomorph.apply_symm_apply] using h
  obtain ⟨hi,hm,_,_⟩ := S.potential_mean_and_variance he heq t s q
  exact abs_height_sub_mean_le_at_heat_center e f f.contMDiff.continuous t s q hlip hi hm z hz y

end BryantBlueprint
