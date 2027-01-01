/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularPartHeat

/-! # Continuity of classical heat fields at regular interior points -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} {F : MetricFlow.{u} (Iio h)}

/-- The continuous trace on an interior regular slab gives continuity at its center
in the original metric-flow spacetime topology. -/
theorem HasFourRegularHeatChart.continuousAt {s : Iio h} {u : F.SpaceTime → ℝ}
    {w : F.SpaceTime} (H : HasFourRegularHeatChart F s u w) : ContinuousAt u w := by
  obtain ⟨φ,-,⟨p,hp⟩,c,d,hcd,hJ,v,-,ht,hv,hheat⟩ := H
  have hit : (p.2 : ℝ) ∈ Ioo c d := by simpa only [← hp, RegularChart.toSpaceTime_time] using ht
  rw [← hp, ← φ.isOpenEmbedding_toSpaceTime.continuousAt_iff]
  let T (q : φ.Carrier × φ.times) := ((q.2 : ℝ), q.1)
  have hT : Continuous T := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  have hc := hheat.jointCont.continuousAt (x := T p)
    (prod_mem_nhds (Icc_mem_nhds hit.1 hit.2) univ_mem)
  apply (hc.comp hT.continuousAt).congr_of_eventuallyEq
  have hn := ((continuous_subtype_val.comp continuous_snd).continuousAt (x := p)).eventually
    (Icc_mem_nhds hit.1 hit.2)
  filter_upwards [hn] with q hq
  exact (hv q.2 hq q.1).symm

/-- For the regular heat characterization, only the continuity at the initial time
needs to be supplied once the local classical PDE is known. -/
theorem classicalHeatOnFourRegularPart_of_initial_trace
    (s : Iio h) (u : F.SpaceTime → ℝ)
    (hinit : ∀ x : F.Slice s, F.HasLocalDimension ⟨s,x⟩ 4 →
      ContinuousWithinAt u {w | s ≤ w.time ∧ F.HasLocalDimension w 4} ⟨s,x⟩)
    (hlocal : ∀ w : F.SpaceTime, s < w.time → F.HasLocalDimension w 4 →
      HasFourRegularHeatChart F s u w) : ClassicalHeatOnFourRegularPart F s u := by
  refine ⟨?_,hlocal⟩
  rintro ⟨t,x⟩ ⟨hst,hr⟩
  rcases lt_or_eq_of_le hst with ht | rfl
  · exact (hlocal _ ht hr).continuousAt.continuousWithinAt
  · exact hinit x hr

end RicciFlow.VolumeDichotomy
