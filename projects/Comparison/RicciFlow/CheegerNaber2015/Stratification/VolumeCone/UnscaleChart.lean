/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.BasedChartScales
import RicciFlow.Geometry.Metric.PositiveRescaling

/-! Return a centered unit cone chart in rescaled distance to the original radius. -/
open scoped NNReal
namespace Metric

/-- A based chart on the magnified unit ball is a chart of the same quality
on the original radius-t ball, with the original center preserved. -/
theorem HasBasedConeChart.of_rescaled_unit {X : Type*} [m : MetricSpace X] {t : ℝ≥0}
    (ht : 0 < t) {k : ℕ} {ε : ℝ} {x : X}
    (h : @HasBasedConeChart X (m.rescale (t : ℝ)⁻¹ (inv_pos.mpr (by exact_mod_cast ht)))
      k ε 1 x) : HasBasedConeChart k ε t x := by
  have ht' : (0 : ℝ) < t := ht
  let m' := m.rescale (t : ℝ)⁻¹ (inv_pos.mpr ht')
  have he (x y : X) : @dist X m.toDist ((Equiv.refl X) x) ((Equiv.refl X) y) =
      (t : ℝ) * @dist X m'.toDist x y := by
    change @dist X m.toDist x y = (t : ℝ) * ((t : ℝ)⁻¹ * @dist X m.toDist x y)
    rw [mul_inv_cancel_left₀ ht'.ne']
  exact @HasBasedConeChart.map_similarity X X m' m k x ε 1 t h t ht' (Equiv.refl X) he (by simp)

end Metric
