/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeDistribution
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeFamilySupport

/-! # Simultaneous weak time equations on one common collection of good slabs

The index represents compact spatial tests. Every open slab and every Baire
patch is chosen before the index; scalar supports are not substituted for the
common closed bad-time set.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Distributions
namespace RicciFlow.VolumeDichotomy

/-- Good-gap endpoint FTC fills the gap component of a retained identity
patch for the actual canonical restriction of the same closed bad set. -/
theorem WeakHeatTimeRetainedIdentityPatch.with_good_gaps
    {U q : ℝ → ℝ} {A B : ℝ} {S V : Set (Ioo A B)}
    (hret : WeakHeatTimeRetainedIdentityPatch U q S V)
    (hgood : WeakHeatTimeGapFTCOff U q S) : WeakHeatTimeRetainedPatch U q S V := by
  intro s hs t ht hst
  let K := weakHeatTimeRetainedBetween S s.val t.val
  refine ⟨hret s hs t ht hst, ?_⟩
  intro p
  have hlK : p.1.1 ∈ K := p.2.1
  have hrK : p.1.2 ∈ K := p.2.2.1
  have hKJ : K ⊆ Ioo A B := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := hu.1
    exact v.property
  have hdisj : Disjoint (Subtype.val '' S) (Ioo p.1.1 p.1.2) := by
    apply Set.disjoint_left.mpr
    intro u huS hu
    have huK : u ∈ K := ⟨huS, hlK.2.1.trans hu.1.le, hu.2.le.trans hrK.2.2⟩
    exact (Set.disjoint_left.mp p.2.2.2.2 huK) hu
  have hFTC := hgood p.1.1 (hKJ hlK) p.1.2 (hKJ hrK) p.2.2.2.1 hdisj
  rw [intervalIntegral.integral_of_le p.2.2.2.1.le, integral_Ioc_eq_integral_Ioo] at hFTC
  exact hFTC.symm

/-- Every index obeys endpoint FTC on each gap off the one common support. -/
theorem weakHeatTime_family_FTC_on_common_support_gap
    {I : Type*} {U q : I → ℝ → ℝ} {A B l r : ℝ} (hAB : A < B)
    (hU : ∀ i, ContinuousOn (U i) (Ioo A B))
    (hq : ∀ i, IntervalIntegrable (q i) volume A B)
    (hl : l ∈ Ioo A B) (hr : r ∈ Ioo A B) (hlr : l < r)
    (hgap : Disjoint (Subtype.val '' weakHeatTimeFamilySupport
      (fun i (t : Ioo A B) => weakHeatTimePrimitive (U i) (q i) A t.val)) (Ioo l r)) :
    ∀ i, (∫ u in l..r, q i u) = U i r - U i l := by
  intro i
  apply weakHeatTime_FTC_on_primitive_support_gap hAB (hU i) (hq i) hl hr hlr
  exact hgap.mono_left (image_mono (weakHeatTimePrimitiveSupport_subset_familySupport
    (fun j (t : Ioo A B) => weakHeatTimePrimitive (U j) (q j) A t.val) i))

/-- A common good open slab carries the weak time equation for every compact
spatial-test index simultaneously. This is the input suitable for joint heat
regularity; no conclusion about smoothness is inferred from a single index. -/
theorem weakHeatTime_family_equationOn_common_gap
    {I : Type*} {U q : I → ℝ → ℝ} {A B l r : ℝ} (hAB : A < B)
    (hU : ∀ i, ContinuousOn (U i) (Ioo A B))
    (hq : ∀ i, IntervalIntegrable (q i) volume A B)
    (hl : l ∈ Ioo A B) (hr : r ∈ Ioo A B) (hlr : l < r)
    (hgap : Disjoint (Subtype.val '' weakHeatTimeFamilySupport
      (fun i (t : Ioo A B) => weakHeatTimePrimitive (U i) (q i) A t.val)) (Ioo l r)) :
    ∀ i, WeakHeatTimeEquationOn (U i) (q i) ⟨Ioo l r, isOpen_Ioo⟩ := by
  intro i
  have hl' : l ∈ uIcc A B := by rw [uIcc_of_le hAB.le]; exact ⟨hl.1.le, hl.2.le⟩
  have hr' : r ∈ uIcc A B := by rw [uIcc_of_le hAB.le]; exact ⟨hr.1.le, hr.2.le⟩
  apply weakHeatTime_equationOn_of_interval_FTC hlr
    ((hq i).mono_set (uIcc_subset_uIcc hl' hr'))
  have hordered (s : ℝ) (hs : s ∈ Ioo l r) (t : ℝ) (ht : t ∈ Ioo l r) (hst : s ≤ t) :
      (∫ u in s..t, q i u) = U i t - U i s := by
    rcases hst.eq_or_lt with hst | hst
    · subst t
      simp
    · have hsub : Ioo s t ⊆ Ioo l r :=
        fun _ hu => ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      exact weakHeatTime_family_FTC_on_common_support_gap hAB hU hq
        ⟨hl.1.trans hs.1, hs.2.trans hr.2⟩ ⟨hl.1.trans ht.1, ht.2.trans hr.2⟩ hst
        (hgap.mono_right hsub) i
  intro s hs t ht
  by_cases hst : s ≤ t
  · exact hordered s hs t ht hst
  · have hh := hordered t ht s hs (le_of_not_ge hst)
    rw [intervalIntegral.integral_symm]
    linarith

/-- Main simultaneous continuation. The Baire callback selects one patch `V`
for the actual coordinate/chart before quantifying over spatial tests. The
closed bad-time set is common to all tests, and every complementary slab
carries every weak equation. -/
theorem weakHeatTime_family_equations_of_retained_patches
    {I : Type*} {U q : I → ℝ → ℝ} {A B : ℝ} (hAB : A < B)
    (hU : ∀ i, ContinuousOn (U i) (Ioo A B))
    (hq : ∀ i, IntervalIntegrable (q i) volume A B)
    (hpatch : ∀ S : Set (Ioo A B), IsClosed S → S.Nonempty →
      (∀ i, WeakHeatTimeGapFTCOff (U i) (q i) S) →
      ∃ V : Set (Ioo A B), IsOpen V ∧ (S ∩ V).Nonempty ∧
        ∀ i, WeakHeatTimeRetainedIdentityPatch (U i) (q i) S V) :
    weakHeatTimeFamilySupport
        (fun i (t : Ioo A B) => weakHeatTimePrimitive (U i) (q i) A t.val) = ∅ ∧
      ∀ i, WeakHeatTimeEquationOn (U i) (q i) ⟨Ioo A B, isOpen_Ioo⟩ := by
  have : LocallyConnectedSpace ℝ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr (by
      intro t V htV
      obtain ⟨a, b, ⟨hat, htb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp htV
      exact ⟨Ioo a b, hsub, isOpen_Ioo, ⟨hat, htb⟩, isConnected_Ioo (hat.trans htb)⟩)
  have : LocallyConnectedSpace (Ioo A B) := isOpen_Ioo.locallyConnectedSpace
  have : PreconnectedSpace (Ioo A B) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hmem (t : Ioo A B) : t.val ∈ uIcc A B := by
    rw [uIcc_of_le hAB.le]; exact ⟨t.property.1.le, t.property.2.le⟩
  have hint (i : I) (t : Ioo A B) : IntervalIntegrable (q i) volume A t.val :=
    (hq i).mono_set (uIcc_subset_uIcc_left (hmem t))
  let H : I → Ioo A B → ℝ := fun i t => weakHeatTimePrimitive (U i) (q i) A t.val
  have hH (i : I) : Continuous (H i) :=
    ((hU i).sub ((intervalIntegral.continuousOn_primitive_interval' (hq i) (a := A)
      (by simp)).mono (fun t ht => hmem ⟨t, ht⟩))).domRestrict
  have hempty : weakHeatTimeFamilySupport H = ∅ := by
    apply weakHeatTime_familySupport_eq_empty_of_support_patch hH
    intro hne
    let S := weakHeatTimeFamilySupport H
    have hS : IsClosed S := weakHeatTimeFamilySupport_isClosed H
    have hgood : ∀ i, WeakHeatTimeGapFTCOff (U i) (q i) S := by
      intro i l hl r hr hlr hdisj
      exact weakHeatTime_family_FTC_on_common_support_gap hAB hU hq hl hr hlr hdisj i
    obtain ⟨V, hV, hSV, hret⟩ := hpatch S hS hne hgood
    refine ⟨V, hV, hSV, ?_⟩
    intro i s hs t ht
    have hFTC := ((hret i).with_good_gaps (hgood i)).FTC hAB (hq i) hS s hs t ht
    have hip := intervalIntegral.integral_interval_sub_left (hint i t) (hint i s)
    dsimp [H, weakHeatTimePrimitive]
    linarith
  refine ⟨hempty, ?_⟩
  intro i
  have hlocal : IsLocallyConstant (H i) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    by_contra ht
    have htS := weakHeatTimePrimitiveSupport_subset_familySupport H i ht
    rw [hempty] at htS
    exact htS
  apply weakHeatTime_equationOn_of_interval_FTC hAB (hq i)
  intro s hs t ht
  have heq := hlocal.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩
  have hip := intervalIntegral.integral_interval_sub_left (hint i ⟨t, ht⟩) (hint i ⟨s, hs⟩)
  dsimp [H, weakHeatTimePrimitive] at heq
  linarith

end RicciFlow.VolumeDichotomy
