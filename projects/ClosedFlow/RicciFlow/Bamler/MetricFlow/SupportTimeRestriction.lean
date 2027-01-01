/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportRestriction
import RicciFlow.Bamler.MetricFlow.FlowIsometry

/-!
# Intrinsic support under restriction of the time domain

Discarding future times can enlarge intrinsic support. At a retained time the
support is unchanged precisely when a nonempty strictly future slice remains,
or the original support was already the whole slice. Under this exact condition
at every retained time, support restriction and time restriction are canonically
flow-isometric, with the original ambient point and kernel maps.
-/

open MeasureTheory ProbabilityTheory Set

universe u

namespace Bamler.MetricFlow

variable {I J : Set ℝ} (F : MetricFlow.{u} I) (hJI : J ⊆ I)

/-- Discarding times can only enlarge the intrinsic support of a retained slice. -/
theorem sliceSupport_subset_restrict (s : J) :
    F.sliceSupport ⟨s, hJI s.property⟩ ⊆ (F.restrict hJI).sliceSupport s := by
  intro x hx
  refine mem_iInter.mpr fun t => mem_iInter.mpr fun hst => mem_iInter.mpr fun y => ?_
  exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx ⟨t, hJI t.property⟩) hst) y

/-- A retained strictly future point identifies both intrinsic supports by the
same original backward transition measure. -/
theorem sliceSupport_restrict_eq_of_future_point (s t : J) (hst : s < t)
    (x : (F.restrict hJI).Slice t) :
    (F.restrict hJI).sliceSupport s = F.sliceSupport ⟨s, hJI s.property⟩ := by
  rw [(F.restrict hJI).sliceSupport_eq_kernel_support s t hst x,
    F.sliceSupport_eq_kernel_support ⟨s, hJI s.property⟩ ⟨t, hJI t.property⟩ hst x]
  rfl

/-- The exact criterion for time restriction to preserve a slice's intrinsic
support, including greatest times and extinction with later empty slices. -/
theorem sliceSupport_restrict_eq_iff (s : J) :
    (F.restrict hJI).sliceSupport s = F.sliceSupport ⟨s, hJI s.property⟩ ↔
      (∃ t : J, s < t ∧ Nonempty ((F.restrict hJI).Slice t)) ∨
        F.sliceSupport ⟨s, hJI s.property⟩ = univ := by
  by_cases hf : ∃ t : J, s < t ∧ Nonempty ((F.restrict hJI).Slice t)
  · obtain ⟨t, hst, ⟨x⟩⟩ := hf
    constructor
    · exact fun _ => Or.inl ⟨t, hst, ⟨x⟩⟩
    · exact fun _ => F.sliceSupport_restrict_eq_of_future_point hJI s t hst x
  · rw [(F.restrict hJI).sliceSupport_eq_univ_of_no_future_point s hf]
    simp only [hf, false_or]
    exact ⟨Eq.symm, Eq.symm⟩

/-- Keeping an intermediate time before every ambient future time preserves
intrinsic support. No nonemptiness assumption is needed: an actual later
probability supplies a point in the intermediate slice, and extinction is
handled by the whole-slice convention. -/
theorem sliceSupport_restrict_eq_of_future_interpolation (s : J)
    (h : ∀ t : I, (s : ℝ) < t → ∃ r : J, s < r ∧ (r : ℝ) ≤ t) :
    (F.restrict hJI).sliceSupport s = F.sliceSupport ⟨s, hJI s.property⟩ := by
  apply (F.sliceSupport_restrict_eq_iff hJI s).mpr
  by_cases hf : ∃ t : I, (⟨s, hJI s.property⟩ : I) < t ∧ Nonempty (F.Slice t)
  · obtain ⟨t, hst, ⟨x⟩⟩ := hf
    obtain ⟨r, hsr, hrt⟩ := h t hst
    have hy : ∃ _y : F.Slice ⟨r, hJI r.property⟩, True :=
      (Filter.Eventually.of_forall (fun _ => True.intro) :
        ∀ᵐ _y ∂F.kernel ⟨r, hJI r.property⟩ t hrt x, True).exists
    obtain ⟨y, _⟩ := hy
    exact Or.inl ⟨r, hsr, ⟨y⟩⟩
  · exact Or.inr (F.sliceSupport_eq_univ_of_no_future_point ⟨s, hJI s.property⟩ hf)

private noncomputable def supportSliceRestrictIsometry (s : J)
    (hs : (F.restrict hJI).sliceSupport s = F.sliceSupport ⟨s, hJI s.property⟩) :
    (F.supportFlow.restrict hJI).Slice s ≃ᵢ (F.restrict hJI).supportFlow.Slice s where
  toEquiv :=
    { toFun := fun x => ⟨x.val, hs.symm ▸ x.property⟩
      invFun := fun x => ⟨x.val, hs ▸ x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ => rfl

/-- Under the exact support-preservation criterion, taking intrinsic support
commutes with restricting time, via the identity on ambient slice points. -/
noncomputable def supportFlowRestrictIsometry
    (h : ∀ s : J, (∃ t : J, s < t ∧ Nonempty ((F.restrict hJI).Slice t)) ∨
      F.sliceSupport ⟨s, hJI s.property⟩ = univ) :
    FlowIsometry (F.supportFlow.restrict hJI) (F.restrict hJI).supportFlow where
  slice s := F.supportSliceRestrictIsometry hJI s
    ((F.sliceSupport_restrict_eq_iff hJI s).mpr (h s))
  map_kernel s t hst x := by
    let es := F.supportSliceRestrictIsometry hJI s
      ((F.sliceSupport_restrict_eq_iff hJI s).mpr (h s))
    let et := F.supportSliceRestrictIsometry hJI t
      ((F.sliceSupport_restrict_eq_iff hJI t).mpr (h t))
    change ((F.supportFlow.restrict hJI).kernel s t hst x).map es =
      (F.restrict hJI).supportFlow.kernel s t hst (et x)
    apply ((F.restrict hJI).supportFlow_measurableEmbedding s).map_injective
    exact (Measure.map_map
      (show Measurable (Subtype.val : (F.restrict hJI).supportFlow.Slice s →
        (F.restrict hJI).Slice s) from measurable_subtype_coe)
      es.continuous.measurable).trans
      ((F.supportFlow_map_kernel ⟨s, hJI s.property⟩ ⟨t, hJI t.property⟩ hst x).trans
        ((F.restrict hJI).supportFlow_map_kernel s t hst (et x)).symm)

/-- The canonical comparison fixes the original ambient point. -/
theorem supportFlowRestrictIsometry_slice_coe
    (h : ∀ s : J, (∃ t : J, s < t ∧ Nonempty ((F.restrict hJI).Slice t)) ∨
      F.sliceSupport ⟨s, hJI s.property⟩ = univ)
    (s : J) (x : (F.supportFlow.restrict hJI).Slice s) :
    ((F.supportFlowRestrictIsometry hJI h).slice s x).val = x.val := rfl

/-- Time sets containing an intermediate retained time before every ambient
future time commute with support restriction, including empty future slices. -/
noncomputable def supportFlowRestrictIsometryOfFutureInterpolation
    (h : ∀ s : J, ∀ t : I, (s : ℝ) < t → ∃ r : J, s < r ∧ (r : ℝ) ≤ t) :
    FlowIsometry (F.supportFlow.restrict hJI) (F.restrict hJI).supportFlow :=
  F.supportFlowRestrictIsometry hJI fun s =>
    (F.sliceSupport_restrict_eq_iff hJI s).mp
      (F.sliceSupport_restrict_eq_of_future_interpolation hJI s (h s))

/-- On an interval time domain, taking intrinsic support commutes with cutting
off at an open upper endpoint. A closed cutoff would in general change the
support of its terminal slice. -/
noncomputable def supportFlowRestrictIioIsometry (hI : OrdConnected I) (a : ℝ) :
    FlowIsometry (F.supportFlow.restrict (show I ∩ Iio a ⊆ I from inter_subset_left))
      (F.restrict (show I ∩ Iio a ⊆ I from inter_subset_left)).supportFlow :=
  F.supportFlowRestrictIsometryOfFutureInterpolation inter_subset_left fun s t hst => by
    have hsa : (s : ℝ) < a := s.property.2
    obtain ⟨r, hsr, hr⟩ := exists_between (lt_min hst hsa)
    have hrt : r < (t : ℝ) := hr.trans_le (min_le_left _ _)
    have hra : r < a := hr.trans_le (min_le_right _ _)
    exact ⟨⟨r, hI.out s.property.1 t.property ⟨hsr.le, hrt.le⟩, hra⟩,
      hsr, hrt.le⟩

/-- The open-cutoff comparison fixes every ambient slice point. -/
theorem supportFlowRestrictIioIsometry_slice_coe (hI : OrdConnected I) (a : ℝ)
    (s : (I ∩ Iio a : Set ℝ))
    (x : (F.supportFlow.restrict (show I ∩ Iio a ⊆ I from inter_subset_left)).Slice s) :
    ((F.supportFlowRestrictIioIsometry hI a).slice s x).val = x.val := rfl

end Bamler.MetricFlow
