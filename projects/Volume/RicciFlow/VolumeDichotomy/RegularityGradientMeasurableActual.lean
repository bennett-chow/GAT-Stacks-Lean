/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityGradientMeasurable
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffMetric
import RicciFlow.VolumeDichotomy.RegularityUnitCoordinate

/-! # Gradient energy of the actual normalized single heat coordinate

The smooth-metric premise is discharged by the actual scaled canonical flow.
Only the original single-coordinate test and a contained time band are used.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {ε r : ℝ} {Y : ℝ → M → ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {μ : ℝ → Measure M}

/-- The true rescaled gradient energy is Borel measurable on every closed
subband of the original normalized test interval, without a separate metric
smoothness or spacetime-coordinate regularity assumption. -/
theorem SingleHeatCoordinateTest.measurable_unit_gradient_energy
    (hY : SingleHeatCoordinateTest hn μ ε r Y) {a b : ℝ} (hab : a ≤ b)
    (hband : Icc a b ⊆ Icc (-ε⁻¹) (-ε)) :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let v := fun t x => r⁻¹ * Y (t / q) x
    Measurable (fun z : Icc a b × M => normGradSqFun (G z.1.val) (v z.1.val) z.2) := by
  intro q G v
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have hb : b < q := (hband ⟨hab, le_rfl⟩).2.trans_lt
    ((neg_neg_of_pos hY.epsilon_pos).trans hq)
  have hmetric := localSignScaledMetric_locallySmoothOn hn (a := a) hq hb
  apply measurable_heat_gradient_energy_on_closed_band hmetric v
  · intro t ht
    have htime : t / q ∈ Icc (-ε⁻¹ * r ^ 2) (-ε * r ^ 2) := by
      rw [show t / q = t * r ^ 2 by dsimp only [q]; rw [div_inv_eq_mul]]
      exact ⟨mul_le_mul_of_nonneg_right (hband ht).1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right (hband ht).2 (sq_nonneg _)⟩
    exact contMDiff_const.mul (hY.spatial_smooth _ htime)
  · intro t ht x
    exact (((hY.unit_tests).1 t (hband ht)).2 x).1

end RicciFlow.VolumeDichotomy
