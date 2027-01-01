/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentBasedSupport

/-! # The actual slice isometries between the two interior tangent families -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h) (hb : b < h)
  (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
  (c : ℝ≥0) [NeZero c]

abbrev closedInteriorBasedTime (s : Iio (0 : ℝ)) :
    (closedInteriorTangentFamily Q full hb z c).times :=
  ⟨s,(closedInteriorTangentFamily_mem_times Q full hb z c).mpr s.2⟩
abbrev closedOriginalBasedTime (s : Iio (0 : ℝ)) :
    (closedOriginalTangentFamily Q full hb z c).times :=
  ⟨s,(closedOriginalTangentFamily_mem_times Q full hb z c).mpr s.2⟩
abbrev closedInteriorOldTime (s : Iio (0 : ℝ)) : Iic (0 : ℝ) :=
  let v := rescaledPointedOldTime (closedLimitInteriorPast Q full hb)
    ⟨0, by simp⟩ z c (closedInteriorBasedTime Q full hb z c s)
  ⟨v,v.2.1⟩
abbrev closedOriginalOldTime (s : Iio (0 : ℝ)) : Q.times :=
  let v := parabolicPreTime (closedOriginalBasedTime Q full hb z c s)
  ⟨v,v.2.1⟩
abbrev closedInteriorPhysicalTime (s : Iio (0 : ℝ)) : Q.times :=
  ⟨b+(closedInteriorOldTime Q full hb z c s : ℝ),by
    rw [full]
    change b+(closedInteriorOldTime Q full hb z c s : ℝ) ≤ h
    have hs0 : (closedInteriorOldTime Q full hb z c s : ℝ) ≤ 0 := by
      simpa only [Set.mem_Iic] using (closedInteriorOldTime Q full hb z c s).2
    linarith⟩

theorem closedInteriorBased_clock_eq (s : Iio (0 : ℝ)) :
    closedInteriorPhysicalTime Q full hb z c s = closedOriginalOldTime Q full hb z c s := by
  apply Subtype.ext
  exact closedInteriorTangentFamily_physical_time Q full hb z c
    (closedInteriorBasedTime Q full hb z c s)

/-- This slice isometry uses only native scaling, support inclusion and the
proved equality of original physical times. No new spatial model is chosen. -/
def closedInteriorBasedSliceIsometry (s : Iio (0 : ℝ)) :
    (closedInteriorTangentFamily Q full hb z c).flow.Slice
      (closedInteriorBasedTime Q full hb z c s) ≃ᵢ
    (closedOriginalTangentFamily Q full hb z c).flow.Slice
      (closedOriginalBasedTime Q full hb z c s) :=
  ScaledMetric.congr c
    (((intrinsicSupportSliceIsometry (closedLimitInteriorPast Q full hb)
      (closedInteriorOldTime Q full hb z c s)
      (closedInteriorPast_sliceSupport_eq_univ Q full hb z _)).symm.trans
        (Q.flow.sliceCongr (closedInteriorBased_clock_eq Q full hb z c s))).trans
      (intrinsicSupportSliceIsometry Q.flow (closedOriginalOldTime Q full hb z c s)
        (Q.sliceSupport_eq_univ _)))

/-- Forgetting the auxiliary scale/support on either side gives the same
original point, after the necessary native slice relabelling. -/
theorem closedInteriorBasedSliceIsometry_coordinates (s : Iio (0 : ℝ))
    (x : (closedInteriorTangentFamily Q full hb z c).flow.Slice
      (closedInteriorBasedTime Q full hb z c s)) :
    (closedInteriorBasedSliceIsometry Q full hb z c s x).val.val =
      Q.flow.sliceCongr (closedInteriorBased_clock_eq Q full hb z c s) x.val.val := rfl

end RicciFlow.VolumeDichotomy
