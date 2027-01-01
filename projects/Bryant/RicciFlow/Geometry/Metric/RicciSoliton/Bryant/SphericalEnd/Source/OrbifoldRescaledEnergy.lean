/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldRicciSpacetime
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyScaleEnergy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RescaledEnergyRows

/-! # Rescaled physical height energy on all orbifold kernel rows -/
noncomputable section
open Set MeasureTheory Manifold Bamler
open scoped ENNReal NNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold.CylindricalModel
universe u v
variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
    {I : Set ℝ} (F : MetricFlow.{v} I) (e : SliceCoordinates X F) (hI : Iio (0 : ℝ) ⊆ I)
    (b : I) (p : F.Slice b) (l : ℝ≥0) [NeZero l] {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}
local notation "R" => F.rescaledPointedPair b p l
local notation "G" => scaleMetric ((l : ℝ) ^ 2)
  (sq_pos_of_pos (NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne l))))
variable (S : CylindricalModel g f)
    (he : IsGeometricPresentation (negativeCoordinates F e hI) d (SmoothOnLifts A)
      (fun _ => driftedHeatOperator g f))
include S he

/-- The original physical heat measure controls the actual Hessian of the
rescaled height, evaluated in each centered uniformizing lift, at every
point in the rescaled support. -/
theorem rescaled_pointed_potential_hessian_energy_le (hb : (b : ℝ) ≤ 0)
    (r : (R).times) (q : (R).flow.Slice r) {α β : ℝ} (hab : α ≤ β) (hβ : β < r) :
    (∫⁻ s in Ioc α β, pointedPastExtendedMean F e b p l r q (fun x =>
      2 * normSq0S (G (g.lift x)) (A.chart x).origin 2
        (hessTensorAt (G (g.lift x)) (fun z => (l : ℝ) * f.lift x z) (A.chart x).origin)) s) ≤
      ENNReal.ofReal (2 * (l : ℝ) ^ 2 / ((r : ℝ) - β)) := by
  let U : SmoothFunction A := ⟨g.ricciDissipation,S.smoothOnLifts_ricciDissipation⟩
  apply lintegral_pointed_energy_le_of_physical F e hI b p l hb r q g.ricciDissipation _
    U.continuous.measurable _
    (fun r q _ _ ha hb => S.lintegral_ricci_dissipation_le he r q ha hb) hab hβ
  intro x
  exact scaled_potential_hessian_energy (S.steady x)
    (NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne l))) (A.chart x).origin

/-- The squared gradient of the rescaled height is measured using the
rescaled centered lift even when the earlier spatial point is singular. -/
theorem rescaled_pointed_potential_gradient_deficit_le {E : ℝ}
    (hE : ∀ x, g.scalar x + g.energy f x = E) (hb : (b : ℝ) ≤ 0)
    {s t : (R).times} (hst : s < t) (q : (R).flow.Slice t) :
    (∫ y, let x := steadyPoint e b p l s y
          E - normGradSqFun (G (g.lift x)) (fun z => (l : ℝ) * f.lift x z) (A.chart x).origin
      ∂((R).flow.kernel s t hst.le q)) ≤ 2 * (l : ℝ) ^ 2 / ((t : ℝ) - s) := by
  have heq (x : X) : E - normGradSqFun (G (g.lift x)) (fun z => (l : ℝ) * f.lift x z)
      (A.chart x).origin = g.scalar x :=
    scaled_potential_gradient_deficit (NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne l)))
      (A.chart x).origin (hE x)
  dsimp only
  simp_rw [heq]
  exact integral_pointed_test_le_of_physical F e hI b p l hb hst q g.scalar
    g.smoothScalar.continuous.measurable (S.integral_scalar_backward_le_two_div he)

end BryantOrbifold.CylindricalModel
