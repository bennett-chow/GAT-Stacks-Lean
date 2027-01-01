/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyRicciSpacetime
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyScaleEnergy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RescaledEnergyRows

/-! # Gradient and Hessian estimates for the rescaled physical height -/
noncomputable section
open Set MeasureTheory Manifold Bamler
open scoped ENNReal NNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle BryantBlueprint.SphericalEnd
namespace BryantBlueprint.SmoothCylindricalModel
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    {I : Set ℝ} (F : MetricFlow.{v} I) (e : SliceCoordinates M F) (hI : Iio (0 : ℝ) ⊆ I)
    (b : I) (p : F.Slice b) (l : ℝ≥0) [NeZero l] {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}
local notation "R" => F.rescaledPointedPair b p l
local notation "G" => scaleMetric ((l : ℝ) ^ 2)
  (sq_pos_of_pos (NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne l)))) g
variable (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation (negativeCoordinates F e hI) d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
include S he

/-- On any strict-past rescaled slab, the twice-squared Hessian of the
physical height in the rescaled metric has vanishing spacetime energy.
The estimate is uniform in the earlier endpoint and the terminal pole. -/
theorem rescaled_pointed_potential_hessian_energy_le (hb : (b : ℝ) ≤ 0)
    (r : (R).times) (q : (R).flow.Slice r) {α β : ℝ} (hab : α ≤ β) (hβ : β < r) :
    (∫⁻ s in Ioc α β, pointedPastExtendedMean F e b p l r q
      (fun x => 2 * normSq0S G x 2 (hessTensorAt G (fun y => (l : ℝ) * f y) x)) s) ≤
      ENNReal.ofReal (2 * (l : ℝ) ^ 2 / ((r : ℝ) - β)) := by
  apply lintegral_pointed_energy_le_of_physical F e hI b p l hb r q
    (fun x => 2 * normSq0S g x 2 (metricRicciAt g x)) _
    (smooth_steady_ricci_dissipation S.steady).continuous.measurable _
    (fun r q _ _ ha hb => S.lintegral_ricci_dissipation_le he r q ha hb) hab hβ
  exact scaled_potential_hessian_energy S.steady (NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne l)))

/-- A physical kernel row sees squared gradient approaching the Hamilton
energy, with deficit bounded by twice the metric scale divided by elapsed
rescaled time. The pole and both times may vary. -/
theorem rescaled_pointed_potential_gradient_deficit_le {E : ℝ} (hE : ∀ y, hamiltonEnergy g f y = E)
    (hb : (b : ℝ) ≤ 0) {s t : (R).times} (hst : s < t) (q : (R).flow.Slice t) :
    (∫ y, E - normGradSqFun G (fun z => (l : ℝ) * f z) (steadyPoint e b p l s y)
      ∂((R).flow.kernel s t hst.le q)) ≤ 2 * (l : ℝ) ^ 2 / ((t : ℝ) - s) := by
  simp_rw [scaled_potential_gradient_deficit (NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne l)))
    _ (hE _)]
  exact integral_pointed_test_le_of_physical F e hI b p l hb hst q (metricScalarAt g)
    (metricScalar_smooth g).continuous.measurable (S.integral_scalar_backward_le_two_div he)

end BryantBlueprint.SmoothCylindricalModel
