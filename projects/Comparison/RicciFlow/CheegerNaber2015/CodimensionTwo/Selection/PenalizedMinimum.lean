import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Interior point selection for a positive, lower semicontinuous extended radius. -/

noncomputable section
open Set Metric
open scoped ENNReal Topology

namespace Metric

/-- Minimizing the radius plus a linear distance penalty produces a center whose
radius drops by at most the penalty slope on the chosen compact set. The radius
may be infinite at other points of the set. -/
theorem exists_penalized_radius_min {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {w : X} (hw : w ∈ K) {f : X → ℝ≥0∞}
    (hf : LowerSemicontinuousOn f K) (hpos : ∀ z ∈ K, 0 < f z)
    {h c : ℝ} (hwf : f w = ENNReal.ofReal h) (hc : 0 ≤ c) :
    ∃ x ∈ K, ∃ t : ℝ, 0 < t ∧ f x = ENNReal.ofReal t ∧
      IsMinOn (fun z => f z + ENNReal.ofReal (c * dist w z)) K x ∧
      t + c * dist w x ≤ h ∧
      ∀ y ∈ K, ENNReal.ofReal (t - c * dist x y) ≤ f y := by
  let penalty := fun z : X => ENNReal.ofReal (c * dist w z)
  have hp : Continuous penalty := ENNReal.continuous_ofReal.comp
    (continuous_const.mul (continuous_const.dist continuous_id))
  have hsum := hf.add (hp.lowerSemicontinuous.lowerSemicontinuousOn K)
  obtain ⟨x, hx, hmin⟩ := hsum.exists_isMinOn ⟨w, hw⟩ hK
  have hbound : f x + penalty x ≤ ENNReal.ofReal h := by
    have h : f x + penalty x ≤ f w + penalty w := hmin hw
    simpa only [hwf, penalty, dist_self, mul_zero, ENNReal.ofReal_zero, add_zero] using h
  have hxf : f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hbound)
  have hh : 0 < h := ENNReal.ofReal_pos.mp (hwf ▸ hpos w hw)
  have hxreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_add hxf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hh.le,
    ENNReal.toReal_ofReal (mul_nonneg hc dist_nonneg)] at hxreal
  refine ⟨x, hx, (f x).toReal, ENNReal.toReal_pos (hpos x hx).ne' hxf,
    (ENNReal.ofReal_toReal hxf).symm, hmin, hxreal, ?_⟩
  intro y hy
  by_cases hyf : f y = ⊤
  · simp [hyf]
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hyf, ENNReal.ofReal_ne_top⟩) (hmin hy)
  change (f x + ENNReal.ofReal (c * dist w x)).toReal ≤
    (f y + ENNReal.ofReal (c * dist w y)).toReal at h
  rw [ENNReal.toReal_add hxf ENNReal.ofReal_ne_top, ENNReal.toReal_add hyf ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hc dist_nonneg),
    ENNReal.toReal_ofReal (mul_nonneg hc dist_nonneg)] at h
  rw [← ENNReal.ofReal_toReal (a := f y) hyf]
  apply ENNReal.ofReal_le_ofReal
  linarith only [h, mul_le_mul_of_nonneg_left (dist_triangle w x y) hc]

end Metric
