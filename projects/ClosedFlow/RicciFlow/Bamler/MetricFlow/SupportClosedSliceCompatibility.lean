/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.SelectedSupport
import RicciFlow.MeasureTheory.Measure.SupportClosedEmbedding

/-!
# Intrinsic support after closed-slice restriction

Closed-slice restrictions containing the intrinsic support retain the original
nonempty slices and have exactly the original intrinsic support under inclusion.
Consequently taking support afterwards recovers the same metric flow, with its
actual kernels. No assumption on the time domain or nonemptiness is required.
-/

open MeasureTheory ProbabilityTheory Set

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F : MetricFlow.{u} I)
variable (S : ∀ t : I, Set (F.Slice t)) (hS : ∀ t, IsClosed (S t))
variable (hSupport : ∀ t, F.sliceSupport t ⊆ S t)

/-- A closed-slice restriction containing intrinsic support preserves exactly
which time slices are nonempty. -/
theorem restrictClosedSlices_nonempty_iff (t : I) :
    Nonempty ((F.restrictClosedSlices S hS hSupport).Slice t) ↔ Nonempty (F.Slice t) := by
  constructor
  · rintro ⟨x⟩
    exact ⟨x.val⟩
  · intro ht
    obtain ⟨x⟩ := (F.supportFlow_nonempty_iff t).mpr ht
    exact ⟨⟨x.val, hSupport t x.property⟩⟩

/-- The intrinsic support after restriction is exactly the original support
viewed inside the chosen closed slice, including the empty-future case. -/
theorem restrictClosedSlices_sliceSupport_eq_preimage (s : I) :
    (F.restrictClosedSlices S hS hSupport).sliceSupport s =
      Subtype.val ⁻¹' F.sliceSupport s := by
  let G := F.restrictClosedSlices S hS hSupport
  by_cases hf : ∃ t : I, s < t ∧ Nonempty (F.Slice t)
  · obtain ⟨t, hst, ht⟩ := hf
    obtain ⟨y⟩ := (F.restrictClosedSlices_nonempty_iff S hS hSupport t).mpr ht
    rw [G.sliceSupport_eq_kernel_support s t hst y,
      F.sliceSupport_eq_kernel_support s t hst y.val]
    have he : Topology.IsClosedEmbedding (Subtype.val : G.Slice s → F.Slice s) :=
      (hS s).isClosedEmbedding_subtypeVal
    have hm : (F.kernel s t hst.le y.val).support =
        Subtype.val '' (G.kernel s t hst.le y).support :=
      (congrArg Measure.support
        (F.restrictClosedSlices_map_kernel S hS hSupport s t hst.le y)).symm.trans
          (Measure.support_map_of_isClosedEmbedding (X := G.Slice s)
            (Y := F.Slice s) (G.kernel s t hst.le y) he)
    rw [hm]
    exact (preimage_image_eq (f := (Subtype.val : G.Slice s → F.Slice s))
      _ Subtype.val_injective).symm
  · have hg : ¬ ∃ t : I, s < t ∧ Nonempty (G.Slice t) := by
      rintro ⟨t, hst, ht⟩
      exact hf ⟨t, hst, (F.restrictClosedSlices_nonempty_iff S hS hSupport t).mp ht⟩
    rw [G.sliceSupport_eq_univ_of_no_future_point s hg,
      F.sliceSupport_eq_univ_of_no_future_point s hf, preimage_univ]
    rfl

private noncomputable def closedSlicesSupportSliceIsometry (s : I) :
    (F.restrictClosedSlices S hS hSupport).supportFlow.Slice s ≃ᵢ F.supportFlow.Slice s where
  toFun x := ⟨x.val.val, by
    exact (congrArg (fun A : Set ((F.restrictClosedSlices S hS hSupport).Slice s) =>
      x.val ∈ A) (F.restrictClosedSlices_sliceSupport_eq_preimage S hS hSupport s)).mp
        x.property⟩
  invFun x := ⟨⟨x.val, hSupport s x.property⟩, by
    rw [F.restrictClosedSlices_sliceSupport_eq_preimage S hS hSupport s]
    exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ => rfl

/-- Taking intrinsic support after any closed-slice restriction containing it
recovers the original support flow via the actual point inclusions. -/
noncomputable def restrictClosedSlicesSupportFlowIsometry :
    FlowIsometry (F.restrictClosedSlices S hS hSupport).supportFlow F.supportFlow where
  slice := F.closedSlicesSupportSliceIsometry S hS hSupport
  map_kernel s t hst x := by
    let G := F.restrictClosedSlices S hS hSupport
    apply (F.supportFlow_measurableEmbedding s).map_injective
    refine Eq.trans ?_ (F.supportFlow_map_kernel s t hst
      (F.closedSlicesSupportSliceIsometry S hS hSupport t x)).symm
    refine (Measure.map_map (μ := G.supportFlow.kernel s t hst x)
      (F.supportFlow_measurableEmbedding s).measurable
      (F.closedSlicesSupportSliceIsometry S hS hSupport s).continuous.measurable).trans ?_
    change (G.supportFlow.kernel s t hst x).map
        ((Subtype.val : G.Slice s → F.Slice s) ∘
          (Subtype.val : G.supportFlow.Slice s → G.Slice s)) = _
    refine (Measure.map_map
      (F.restrictClosedSlices_measurableEmbedding S hS s).measurable
      (G.supportFlow_measurableEmbedding s).measurable).symm.trans ?_
    exact (congrArg (fun η : Measure (G.Slice s) => η.map Subtype.val)
      (G.supportFlow_map_kernel s t hst x)).trans
        (F.restrictClosedSlices_map_kernel S hS hSupport s t hst x.val)

/-- The support comparison simply removes the intermediate closed-slice subtype. -/
theorem restrictClosedSlicesSupportFlowIsometry_slice_coe (s : I)
    (x : (F.restrictClosedSlices S hS hSupport).supportFlow.Slice s) :
    ((F.restrictClosedSlicesSupportFlowIsometry S hS hSupport).slice s x).val = x.val.val := rfl

/-- Normalizing only selected times first has no effect on the final support
flow. This uses the existing selected-time constructor without choosing points. -/
noncomputable def supportFlowOnSupportFlowIsometry (A : Set ℝ) :
    FlowIsometry (F.supportFlowOn A).supportFlow F.supportFlow := by
  unfold supportFlowOn
  exact F.restrictClosedSlicesSupportFlowIsometry _ _ _

/-- The selected-time normalization comparison retains the original point. -/
theorem supportFlowOnSupportFlowIsometry_slice_coe (A : Set ℝ) (s : I)
    (x : (F.supportFlowOn A).supportFlow.Slice s) :
    ((F.supportFlowOnSupportFlowIsometry A).slice s x).val = x.val.val := rfl

end Bamler.MetricFlow
