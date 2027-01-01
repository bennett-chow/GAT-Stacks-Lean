/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeEquation

/-! # Explicit retained-integral patch data consumed by the Baire continuation -/
noncomputable section
open Set MeasureTheory TopologicalSpace
namespace RicciFlow.VolumeDichotomy

/-- The actual relatively closed bad times between two retained endpoints. -/
def weakHeatTimeRetainedBetween {A B : ℝ} (S : Set (Ioo A B)) (s t : ℝ) : Set ℝ :=
  Subtype.val '' S ∩ Icc s t

/-- Relative closedness suffices for compactness after restricting between
two interior endpoints. The retained set is constructed rather than supplied. -/
theorem weakHeatTimeRetainedBetween_isCompact {A B s t : ℝ} {S : Set (Ioo A B)}
    (hS : IsClosed S) (hs : s ∈ Ioo A B) (ht : t ∈ Ioo A B) :
    IsCompact (weakHeatTimeRetainedBetween S s t) := by
  let f : Icc s t → Ioo A B := fun u =>
    ⟨u.val, hs.1.trans_le u.property.1, u.property.2.trans_lt ht.2⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hcompact : IsCompact (f ⁻¹' S) := (hS.preimage hf).isCompact
  have hEq : Subtype.val '' (f ⁻¹' S) = weakHeatTimeRetainedBetween S s t := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨f v, hv, rfl⟩, v.property⟩
    · rintro ⟨⟨v, hv, hvu⟩, hu⟩
      refine ⟨⟨u, hu⟩, ?_, rfl⟩
      have hfv : f ⟨u, hu⟩ = v := Subtype.ext hvu.symm
      simpa only [mem_preimage, hfv] using hv
  rw [← hEq]
  exact hcompact.image continuous_subtype_val

/-- Patch data in literal integrals: the retained temporal contribution and
true signed endpoint increments, together with FTC on the genuine open gaps.
No weak equation, derivative of the interpolant, or absolute continuity is input. -/
def WeakHeatTimeRetainedPatch {A B : ℝ} (U q : ℝ → ℝ)
    (S V : Set (Ioo A B)) : Prop :=
  ∀ s ∈ S ∩ V, ∀ t ∈ S ∩ V, s.val ≤ t.val →
    let K := weakHeatTimeRetainedBetween S s.val t.val
    ((∫ u in K, q u) + ∑' p : timeGapEndpointPairs K, (U p.1.2 - U p.1.1) =
      U t.val - U s.val) ∧
    (∀ p : timeGapEndpointPairs K,
      U p.1.2 - U p.1.1 = ∫ u in Ioo p.1.1 p.1.2, q u)

/-- Explicit retained-integral data imply the pairwise FTC needed by the
closed primitive-support argument, including reversed endpoints. -/
theorem WeakHeatTimeRetainedPatch.FTC {A B : ℝ} (hAB : A < B)
    {U q : ℝ → ℝ} (hq : IntervalIntegrable q volume A B)
    {S V : Set (Ioo A B)} (hS : IsClosed S) (hpatch : WeakHeatTimeRetainedPatch U q S V) :
    ∀ s ∈ S ∩ V, ∀ t ∈ S ∩ V,
      (∫ u in s.val..t.val, q u) = U t.val - U s.val := by
  have hordered (s : Ioo A B) (hs : s ∈ S ∩ V) (t : Ioo A B) (ht : t ∈ S ∩ V)
      (hst : s.val ≤ t.val) : (∫ u in s.val..t.val, q u) = U t.val - U s.val := by
    let K := weakHeatTimeRetainedBetween S s.val t.val
    have hK : IsCompact K := weakHeatTimeRetainedBetween_isCompact hS s.property t.property
    have hsK : s.val ∈ K := ⟨⟨s, hs.1, rfl⟩, le_rfl, hst⟩
    have htK : t.val ∈ K := ⟨⟨t, ht.1, rfl⟩, hst, le_rfl⟩
    have hs' : s.val ∈ uIcc A B := by
      rw [uIcc_of_le hAB.le]; exact ⟨s.property.1.le, s.property.2.le⟩
    have ht' : t.val ∈ uIcc A B := by
      rw [uIcc_of_le hAB.le]; exact ⟨t.property.1.le, t.property.2.le⟩
    obtain ⟨hret, hgap⟩ := hpatch s hs t ht hst
    exact weakHeatTime_FTC_of_retained_identity hK hsK htK hst inter_subset_right
      (hq.mono_set (uIcc_subset_uIcc hs' ht')) hret hgap
  intro s hs t ht
  by_cases hst : s.val ≤ t.val
  · exact hordered s hs t ht hst
  · have hh := hordered t ht s hs (le_of_not_ge hst)
    rw [intervalIntegral.integral_symm]
    linarith

/-- End-user Baire continuation from the actual integrated retained-time
identity and true good-gap endpoint contributions. This concludes the ordinary
local distributional heat equation in time on every smooth compact time test. -/
theorem weakHeatTime_equationOn_of_integrated_retained_patches
    {U q : ℝ → ℝ} {A B : ℝ} (hAB : A < B)
    (hU : ContinuousOn U (Ioo A B)) (hq : IntervalIntegrable q volume A B)
    (hpatch : ∀ S : Set (Ioo A B), IsClosed S → S.Nonempty →
      ∃ V : Set (Ioo A B), IsOpen V ∧ (S ∩ V).Nonempty ∧
        WeakHeatTimeRetainedPatch U q S V) :
    WeakHeatTimeEquationOn U q ⟨Ioo A B, isOpen_Ioo⟩ := by
  apply weakHeatTime_equationOn_of_closed_retained_patch hAB hU hq
  intro S hS hne
  obtain ⟨V, hV, hSV, hret⟩ := hpatch S hS hne
  exact ⟨V, hV, hSV, hret.FTC hAB hq hS⟩

end RicciFlow.VolumeDichotomy
