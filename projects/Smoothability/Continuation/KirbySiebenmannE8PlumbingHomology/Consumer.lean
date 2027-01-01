import Continuation.KirbySiebenmannE8PlumbingHomology.All

/-! Unique decomposition on the eight actual compact-core inclusions and simple connectivity. -/
noncomputable section
open Smoothability.Kummer Smoothability.EightPlumbing DifferentialGeometry.Topology

example (z : integralSingularHomology 2 Plumbing) :
    ∃! c : Fin 8 → integralSingularHomology 2 ProjectiveLine,
      ∑ i, integralSingularHomologyMap 2 (core i) (c i) = z := by
  obtain ⟨c, hc⟩ := core_homology_sum_bijective.surjective z
  exact ⟨c, hc, fun b hb => core_homology_sum_bijective.injective (hb.trans hc.symm)⟩

example : SimplyConnectedSpace Plumbing := simplyConnectedSpace_plumbing
