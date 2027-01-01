/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeSupport
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeRetained
import Mathlib.Topology.Order.IntermediateValue

/-! # Local ordinary FTC from the relatively closed bad-set patch argument -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- On an open time interval, retained FTC on a relatively open patch of every
nonempty relatively closed bad set eliminates the closed primitive support.
The hypotheses use actual time integrals and the conclusion is ordinary FTC. -/
theorem weakHeatTime_FTC_on_interval_of_closed_patch
    {U q : ℝ → ℝ} {A B : ℝ} (hAB : A < B)
    (hU : ContinuousOn U (Ioo A B)) (hq : IntervalIntegrable q volume A B)
    (hpatch : ∀ S : Set (Ioo A B), IsClosed S → S.Nonempty →
      ∃ V : Set (Ioo A B), IsOpen V ∧ (S ∩ V).Nonempty ∧
        ∀ s ∈ S ∩ V, ∀ t ∈ S ∩ V,
          (∫ u in s.val..t.val, q u) = U t.val - U s.val) :
    ∀ s ∈ Ioo A B, ∀ t ∈ Ioo A B, (∫ u in s..t, q u) = U t - U s := by
  have : LocallyConnectedSpace ℝ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr (by
      intro t V htV
      obtain ⟨a, b, ⟨hat, htb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp htV
      exact ⟨Ioo a b, hsub, isOpen_Ioo, ⟨hat, htb⟩, isConnected_Ioo (hat.trans htb)⟩)
  have : LocallyConnectedSpace (Ioo A B) := isOpen_Ioo.locallyConnectedSpace
  have : PreconnectedSpace (Ioo A B) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hmem (t : Ioo A B) : t.val ∈ uIcc A B := by
    rw [uIcc_of_le hAB.le]
    exact ⟨t.property.1.le, t.property.2.le⟩
  have hint (t : Ioo A B) : IntervalIntegrable q volume A t.val :=
    hq.mono_set (uIcc_subset_uIcc_left (hmem t))
  let H : Ioo A B → ℝ := fun t => U t.val - ∫ u in A..t.val, q u
  have hp : ContinuousOn (fun t => ∫ u in A..t, q u) (Ioo A B) :=
    (intervalIntegral.continuousOn_primitive_interval' hq (a := A) (by simp)).mono
      (fun t ht => hmem ⟨t, ht⟩)
  have hH : Continuous H := (hU.sub hp).domRestrict
  have hconst : IsLocallyConstant H := by
    apply weakHeatTime_locallyConstant_of_closed_patch hH
    intro S hS hne
    obtain ⟨V, hV, hSV, hret⟩ := hpatch S hS hne
    refine ⟨V, hV, hSV, ?_⟩
    intro s hs t ht
    have hst := hret s hs t ht
    have hip := intervalIntegral.integral_interval_sub_left (hint t) (hint s)
    dsimp [H]
    linarith
  intro s hs t ht
  have hst := hconst.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩
  have hip := intervalIntegral.integral_interval_sub_left (hint ⟨t, ht⟩) (hint ⟨s, hs⟩)
  dsimp [H] at hst
  linarith

end RicciFlow.VolumeDichotomy
