/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PublishedTangentGeometry
import RicciFlow.VolumeDichotomy.TangentRebasedPair
import RicciFlow.VolumeDichotomy.TangentKernelMap
import RicciFlow.Bamler.MetricFlow.PairIsometry

/-! # The two literal clocks of an interior based tangent family -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h) (hb : b < h)
  (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
  (c : ℝ≥0) [NeZero c]

/-- The same original based pole, with only its native time proof retained. -/
abbrev closedInteriorBasedPole : Q.times := (closedLimitInteriorPole Q full hb z).time

/-- The target family used by native tangent convergence before changing its clock. -/
abbrev closedInteriorTangentFamily :=
  (closedLimitInteriorPast Q full hb).rescaledPointedPair ⟨0, by simp⟩ z c

/-- The original pair based at the same original point and rescaled with
its actual original physical time shift. No new distinguished measure occurs. -/
abbrev closedOriginalTangentFamily :=
  (Q.pointedPast (closedInteriorBasedPole Q full hb z) z).parabolicRescale c (-((c:ℝ)^2*b))

/-- The translated tangent family has exactly the negative actual times. -/
theorem closedInteriorTangentFamily_mem_times {s : ℝ} :
    s ∈ (closedInteriorTangentFamily Q full hb z c).times ↔ s < 0 := by
  change (s-(-((c:ℝ)^2*0)))/(c:ℝ)^2 ∈ Iic (0 : ℝ) ∩ Iio (0 : ℝ) ↔ s < 0
  simp only [mul_zero,neg_zero,sub_zero,mem_inter_iff,mem_Iic,mem_Iio]
  have he : s/(c:ℝ)^2 < 0 ↔ s < 0 := by simpa only [zero_mul] using
      (div_lt_iff₀ (sq_scale_pos (c := c)) : s/(c:ℝ)^2 < 0 ↔ s < 0*(c:ℝ)^2)
  rw [he]
  exact ⟨And.right,fun hs => ⟨(div_neg_of_neg_of_pos hs (sq_scale_pos (c := c))).le,hs⟩⟩

/-- The original based-and-rescaled pair has exactly the same negative
actual times; the terminal slice is omitted on both sides. -/
theorem closedOriginalTangentFamily_mem_times {s : ℝ} :
    s ∈ (closedOriginalTangentFamily Q full hb z c).times ↔ s < 0 := by
  change (s-(-((c:ℝ)^2*b)))/(c:ℝ)^2 ∈ Q.times ∩ Iio (b+0) ↔ s < 0
  rw [normalizedPast_old_time,full]
  simp only [mem_inter_iff,mem_Iic,mem_Iio,add_zero]
  have he : b+s/(c:ℝ)^2 < b ↔ s < 0 := by
    constructor
    · intro hs
      have hd : s/(c:ℝ)^2 < 0 := by linarith
      simpa only [zero_mul] using (div_lt_iff₀ (sq_scale_pos (c := c))).mp hd
    · intro hs
      have hd := div_neg_of_neg_of_pos hs (sq_scale_pos (c := c))
      linarith
  rw [he]
  exact ⟨And.right,fun hs =>
    ⟨(by have hd := div_neg_of_neg_of_pos hs (sq_scale_pos (c := c)); linarith),hs⟩⟩

/-- The affine original time is identical for the two based constructions. -/
theorem closedInteriorTangentFamily_physical_time
    (s : (closedInteriorTangentFamily Q full hb z c).times) :
    b+(rescaledPointedOldTime (closedLimitInteriorPast Q full hb)
      ⟨0, by simp⟩ z c s : ℝ) =
      ((s : ℝ)-(-((c:ℝ)^2*b)))/(c:ℝ)^2 := by
  rw [rescaledPointedOldTime_coe,normalizedPast_old_time]
  simp

end RicciFlow.VolumeDichotomy
