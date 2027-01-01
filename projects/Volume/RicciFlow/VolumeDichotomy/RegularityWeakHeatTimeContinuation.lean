/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimePatch

/-! # Continuation from retained identities on the defect's own closed support

Only the integrated retained identity is requested on a Baire patch. FTC on
complementary gaps is proved from the definition of the closed primitive
support, so it is not assumed for arbitrary relatively closed sets.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Distributions
namespace RicciFlow.VolumeDichotomy

/-- The actual primitive of the scalar distribution defect. -/
def weakHeatTimePrimitive (U q : ℝ → ℝ) (A t : ℝ) : ℝ := U t - ∫ u in A..t, q u

/-- The support-patch form of the closed-support contradiction. -/
theorem weakHeatTime_locallyConstant_of_support_patch
    {T : Type*} [TopologicalSpace T] [LocallyConnectedSpace T] {H : T → ℝ}
    (hH : Continuous H)
    (hpatch : (weakHeatTimePrimitiveSupport H).Nonempty →
      ∃ V : Set T, IsOpen V ∧ (weakHeatTimePrimitiveSupport H ∩ V).Nonempty ∧
        ∀ s ∈ weakHeatTimePrimitiveSupport H ∩ V,
          ∀ t ∈ weakHeatTimePrimitiveSupport H ∩ V, H s = H t) : IsLocallyConstant H := by
  apply (IsLocallyConstant.iff_eventually_eq H).mpr
  intro x
  by_contra hx
  let S := weakHeatTimePrimitiveSupport H
  obtain ⟨V, hV, ⟨t, htS, htV⟩, hret⟩ := hpatch ⟨x, hx⟩
  obtain ⟨W, hWV, hW, htW, hWconn⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance) t V (hV.mem_nhds htV)
  have : PreconnectedSpace W := Subtype.preconnectedSpace hWconn.isPreconnected
  let S' : Set W := {s | s.val ∈ S}
  have hconst : ∀ s : W, H s.val = H t := by
    apply weakHeatTime_constant_of_retained_constant (hH.comp continuous_subtype_val)
      (S := S') (C := H t) ⟨⟨t, htW⟩, htS⟩
    · intro s hs
      exact hret s.val ⟨hs, hWV s.property⟩ t ⟨htS, htV⟩
    · intro s hs
      have hsGood : s.val ∈ weakHeatTimeConstantLocus H := by
        change ¬s.val ∈ (weakHeatTimeConstantLocus H)ᶜ at hs
        exact not_not.mp hs
      exact continuous_subtype_val.continuousAt.tendsto.eventually hsGood
  apply htS
  change ∀ᶠ s in 𝓝 t, H s = H t
  filter_upwards [hW.mem_nhds htW] with s hs
  exact hconst ⟨s, hs⟩

/-- Local constancy on an open gap and continuity at both endpoints give the
same primitive value at those endpoints. -/
theorem weakHeatTime_eq_endpoints_of_constant_gap {H : ℝ → ℝ} {l r : ℝ}
    (hlr : l < r) (hH : ContinuousOn H (Icc l r))
    (hgap : IsLocallyConstant (fun t : Ioo l r => H t.val)) : H l = H r := by
  have : PreconnectedSpace (Ioo l r) := Subtype.preconnectedSpace isPreconnected_Ioo
  let m : Ioo l r := ⟨(l + r) / 2, by constructor <;> linarith⟩
  have hconst (t : ℝ) (ht : t ∈ Ioo l r) : H t = H m.val :=
    hgap.apply_eq_of_preconnectedSpace ⟨t, ht⟩ m
  have hl : l ∈ closure (Ioo l r) := by rw [closure_Ioo hlr.ne]; exact left_mem_Icc.mpr hlr.le
  have hr : r ∈ closure (Ioo l r) := by rw [closure_Ioo hlr.ne]; exact right_mem_Icc.mpr hlr.le
  have hlC : H l = H m.val := ContinuousWithinAt.eq_const_of_mem_closure
    ((hH l (left_mem_Icc.mpr hlr.le)).mono Ioo_subset_Icc_self) hl hconst
  have hrC : H r = H m.val := ContinuousWithinAt.eq_const_of_mem_closure
    ((hH r (right_mem_Icc.mpr hlr.le)).mono Ioo_subset_Icc_self) hr hconst
  exact hlC.trans hrC.symm

/-- Every genuine gap off the closed primitive support obeys actual endpoint
FTC. Thus the corresponding local distributional defect vanishes by IBP. -/
theorem weakHeatTime_FTC_on_primitive_support_gap
    {U q : ℝ → ℝ} {A B l r : ℝ} (hAB : A < B)
    (hU : ContinuousOn U (Ioo A B)) (hq : IntervalIntegrable q volume A B)
    (hl : l ∈ Ioo A B) (hr : r ∈ Ioo A B) (hlr : l < r)
    (hgap : Disjoint
      (Subtype.val '' weakHeatTimePrimitiveSupport
        (fun t : Ioo A B => weakHeatTimePrimitive U q A t.val)) (Ioo l r)) :
    (∫ u in l..r, q u) = U r - U l := by
  let H := weakHeatTimePrimitive U q A
  have hcc : Icc l r ⊆ Ioo A B := fun t ht =>
    ⟨hl.1.trans_le ht.1, ht.2.trans_lt hr.2⟩
  have hmem (t : ℝ) (ht : t ∈ Ioo A B) : t ∈ uIcc A B := by
    rw [uIcc_of_le hAB.le]; exact ⟨ht.1.le, ht.2.le⟩
  have hH : ContinuousOn H (Ioo A B) :=
    hU.sub ((intervalIntegral.continuousOn_primitive_interval' hq (a := A) (by simp)).mono hmem)
  let f : Ioo l r → Ioo A B := fun t => ⟨t.val, hcc ⟨t.property.1.le, t.property.2.le⟩⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hlocal : IsLocallyConstant (fun t : Ioo l r => H t.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have hgood : f t ∈ weakHeatTimeConstantLocus
        (fun s : Ioo A B => weakHeatTimePrimitive U q A s.val) := by
      by_contra hbad
      exact (Set.disjoint_left.mp hgap ⟨f t, hbad, rfl⟩) t.property
    exact hf.continuousAt.tendsto.eventually hgood
  have heq := weakHeatTime_eq_endpoints_of_constant_gap hlr (hH.mono hcc) hlocal
  have hip := intervalIntegral.integral_interval_sub_left
    (hq.mono_set (uIcc_subset_uIcc_left (hmem r hr)))
    (hq.mono_set (uIcc_subset_uIcc_left (hmem l hl)))
  dsimp [H, weakHeatTimePrimitive] at heq
  linarith

/-- Actual endpoint FTC on every open gap off a relatively closed bad set.
This is the usable good-gap input supplied by the classical local heat equation. -/
def WeakHeatTimeGapFTCOff {A B : ℝ} (U q : ℝ → ℝ) (S : Set (Ioo A B)) : Prop :=
  ∀ l ∈ Ioo A B, ∀ r ∈ Ioo A B, l < r →
    Disjoint (Subtype.val '' S) (Ioo l r) → (∫ u in l..r, q u) = U r - U l

/-- The precise integrated retained identity produced by the spatial FTC;
no good-gap hypothesis is requested here. -/
def WeakHeatTimeRetainedIdentityPatch {A B : ℝ} (U q : ℝ → ℝ)
    (S V : Set (Ioo A B)) : Prop :=
  ∀ s ∈ S ∩ V, ∀ t ∈ S ∩ V, s.val ≤ t.val →
    let K := weakHeatTimeRetainedBetween S s.val t.val
    (∫ u in K, q u) + ∑' p : timeGapEndpointPairs K, (U p.1.2 - U p.1.1) =
      U t.val - U s.val

/-- At the actual closed primitive support, good-gap FTC is derived. Thus an
integrated retained identity supplies the full patch data without adding a
gap equation for arbitrary relatively closed time sets. -/
theorem WeakHeatTimeRetainedIdentityPatch.on_primitive_support
    {U q : ℝ → ℝ} {A B : ℝ} (hAB : A < B)
    (hU : ContinuousOn U (Ioo A B)) (hq : IntervalIntegrable q volume A B)
    {V : Set (Ioo A B)}
    (hret : WeakHeatTimeRetainedIdentityPatch U q
      (weakHeatTimePrimitiveSupport (fun t : Ioo A B => weakHeatTimePrimitive U q A t.val)) V) :
    WeakHeatTimeRetainedPatch U q
      (weakHeatTimePrimitiveSupport (fun t : Ioo A B => weakHeatTimePrimitive U q A t.val)) V := by
  let S := weakHeatTimePrimitiveSupport
    (fun t : Ioo A B => weakHeatTimePrimitive U q A t.val)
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
  have hFTC := weakHeatTime_FTC_on_primitive_support_gap hAB hU hq (hKJ hlK) (hKJ hrK)
    p.2.2.2.1 hdisj
  rw [intervalIntegral.integral_of_le p.2.2.2.1.le, integral_Ioc_eq_integral_Ioo] at hFTC
  exact hFTC.symm

/-- A proved ordinary interval FTC gives the weak equation on all smooth
compact time tests in the open interval. -/
theorem weakHeatTime_equationOn_of_interval_FTC {U q : ℝ → ℝ} {A B : ℝ}
    (hAB : A < B) (hq : IntervalIntegrable q volume A B)
    (hFTC : ∀ s ∈ Ioo A B, ∀ t ∈ Ioo A B, (∫ u in s..t, q u) = U t - U s) :
    WeakHeatTimeEquationOn U q ⟨Ioo A B, isOpen_Ioo⟩ := by
  intro φ
  obtain ⟨a, b, ha, hb, hab, hφ⟩ :=
    weakHeatTime_compact_enclosing_interval φ.hasCompactSupport hAB φ.tsupport_subset
  have ha' : a ∈ uIcc A B := by rw [uIcc_of_le hAB.le]; exact ⟨ha.1.le, ha.2.le⟩
  have hb' : b ∈ uIcc A B := by rw [uIcc_of_le hAB.le]; exact ⟨hb.1.le, hb.2.le⟩
  apply weakHeatTimeDefect_eq_zero_of_FTC φ hab.le
    (hq.mono_set (uIcc_subset_uIcc ha' hb'))
  · intro t ht
    exact hFTC a ha t ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  · exact hφ

/-- Main continuation theorem. The Baire callback supplies only the literal
integrated retained identity on a relatively open part of each nonempty
relatively closed bad set. On its own closed support the primitive defect
fills every complementary gap, yielding ordinary weak-in-time IBP globally on
the open interval. No derivative or absolute continuity of `U` is input. -/
theorem weakHeatTime_equationOn_of_retained_identity_patches
    {U q : ℝ → ℝ} {A B : ℝ} (hAB : A < B)
    (hU : ContinuousOn U (Ioo A B)) (hq : IntervalIntegrable q volume A B)
    (hpatch : ∀ S : Set (Ioo A B), IsClosed S → S.Nonempty →
      WeakHeatTimeGapFTCOff U q S →
      ∃ V : Set (Ioo A B), IsOpen V ∧ (S ∩ V).Nonempty ∧
        WeakHeatTimeRetainedIdentityPatch U q S V) :
    WeakHeatTimeEquationOn U q ⟨Ioo A B, isOpen_Ioo⟩ := by
  have : LocallyConnectedSpace ℝ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr (by
      intro t V htV
      obtain ⟨a, b, ⟨hat, htb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp htV
      exact ⟨Ioo a b, hsub, isOpen_Ioo, ⟨hat, htb⟩, isConnected_Ioo (hat.trans htb)⟩)
  have : LocallyConnectedSpace (Ioo A B) := isOpen_Ioo.locallyConnectedSpace
  have : PreconnectedSpace (Ioo A B) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hmem (t : Ioo A B) : t.val ∈ uIcc A B := by
    rw [uIcc_of_le hAB.le]; exact ⟨t.property.1.le, t.property.2.le⟩
  have hint (t : Ioo A B) : IntervalIntegrable q volume A t.val :=
    hq.mono_set (uIcc_subset_uIcc_left (hmem t))
  let H : Ioo A B → ℝ := fun t => weakHeatTimePrimitive U q A t.val
  have hp : ContinuousOn (fun t => ∫ u in A..t, q u) (Ioo A B) :=
    (intervalIntegral.continuousOn_primitive_interval' hq (a := A) (by simp)).mono
      (fun t ht => hmem ⟨t, ht⟩)
  have hH : Continuous H := (hU.sub hp).domRestrict
  have hconst : IsLocallyConstant H := by
    apply weakHeatTime_locallyConstant_of_support_patch hH
    intro hne
    let S := weakHeatTimePrimitiveSupport H
    have hS : IsClosed S := weakHeatTimePrimitiveSupport_isClosed H
    have hgood : WeakHeatTimeGapFTCOff U q S := by
      intro l hl r hr hlr hdisj
      exact weakHeatTime_FTC_on_primitive_support_gap hAB hU hq hl hr hlr hdisj
    obtain ⟨V, hV, hSV, hret⟩ := hpatch S hS hne hgood
    refine ⟨V, hV, hSV, ?_⟩
    intro s hs t ht
    have hFTC := (hret.on_primitive_support hAB hU hq).FTC hAB hq hS s hs t ht
    have hip := intervalIntegral.integral_interval_sub_left (hint t) (hint s)
    dsimp [H, weakHeatTimePrimitive]
    linarith
  apply weakHeatTime_equationOn_of_interval_FTC hAB hq
  intro s hs t ht
  have heq := hconst.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩
  have hip := intervalIntegral.integral_interval_sub_left (hint ⟨t, ht⟩) (hint ⟨s, hs⟩)
  dsimp [H, weakHeatTimePrimitive] at heq
  linarith

end RicciFlow.VolumeDichotomy
