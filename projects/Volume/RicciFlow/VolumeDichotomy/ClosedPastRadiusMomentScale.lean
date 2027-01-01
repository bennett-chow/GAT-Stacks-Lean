/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Homogeneous radius-tail algebra, with the physical radius retained -/
noncomputable section
namespace RicciFlow.VolumeDichotomy

/-- The small-scale covering expression has exactly dimension-four volume homogeneity. -/
theorem closedPast_small_tail_scale {r s c a : ℝ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) :
    (2*s/(c*r))^a*r^6 = (2/c)^a*r^(6-a)*s^a := by
  have he : 2*s/(c*r) = (2/c)*(s/r) := by field_simp
  rw [he,Real.mul_rpow (by positivity : 0 ≤ 2/c) (by positivity : 0 ≤ s/r),
    Real.div_rpow hs.le hr.le,Real.rpow_sub hr]
  rw [← Real.rpow_natCast r 6]
  field_simp [(Real.rpow_pos_of_pos hr a).ne']
  ring_nf

/-- Above a fixed relative threshold, coarse volume is absorbed into a power tail. -/
theorem closedPast_coarse_tail_scale {r s θ a B : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (ha : 0 ≤ a) (hB : 0 ≤ B) (hlo : θ * r ≤ s) :
    B*r^6 ≤ (B*θ^(-a))*r^(6-a)*s^a := by
  have hpow := Real.rpow_le_rpow (mul_nonneg hθ.le hr.le) hlo ha
  have hθid : θ^(-a)*θ^a = 1 := by rw [← Real.rpow_add hθ]; simp
  have hrid : r^(6-a)*r^a = r^6 := by
    rw [← Real.rpow_add hr]
    rw [sub_add_cancel]
    exact_mod_cast Real.rpow_natCast r 6
  calc
    B*r^6 = B*(θ^(-a)*θ^a)*(r^(6-a)*r^a) := by rw [hθid,hrid]; ring
    _ = (B*θ^(-a))*r^(6-a)*(θ*r)^a := by rw [Real.mul_rpow hθ.le hr.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end RicciFlow.VolumeDichotomy
