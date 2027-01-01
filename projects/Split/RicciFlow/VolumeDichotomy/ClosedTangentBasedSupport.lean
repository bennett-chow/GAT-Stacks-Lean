/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentBasedClocks
import RicciFlow.VolumeDichotomy.TangentRescaledSlice
import RicciFlow.Bamler.MetricFlow.PairTimewiseUniqueness

/-! # Actual full supports of the translated interior source -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h) (hb : b < h)
  (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)

include z in
/-- The translated full source flow retains full intrinsic support on every
slice, derived from the original pair's literal full support. -/
theorem closedInteriorPast_sliceSupport_eq_univ
    (s : Iic (0 : ℝ)) : (closedLimitInteriorPast Q full hb).sliceSupport s = univ := by
  let F := closedLimitInteriorPast Q full hb
  have hs0 : (s : ℝ) ≤ 0 := by simpa only [Set.mem_Iic] using s.2
  rcases lt_or_eq_of_le hs0 with hs | hs
  · rw [F.sliceSupport_eq_kernel_support s ⟨0, by simp⟩ hs z]
    let qs : Q.times := ⟨b+s,by rw [full]; change b+(s : ℝ) ≤ h; linarith [s.2]⟩
    let qt := closedInteriorBasedPole Q full hb z
    have hst : qs < qt := by change b+(s : ℝ) < b+0; linarith
    have hQ := Q.sliceSupport_eq_univ qs
    rw [Q.flow.sliceSupport_eq_kernel_support qs qt hst z] at hQ
    exact hQ
  · exact F.sliceSupport_eq_univ_of_greatest s (fun t => by
      change (t : ℝ) ≤ s
      have ht0 : (t : ℝ) ≤ 0 := by simpa only [Set.mem_Iic] using t.2
      linarith)

end RicciFlow.VolumeDichotomy
