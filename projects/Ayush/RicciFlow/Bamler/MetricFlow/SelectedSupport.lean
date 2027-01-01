/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportRestriction
import RicciFlow.Bamler.MetricFlow.SupportConcentration
import RicciFlow.Bamler.MetricFlow.ClosedSliceContinuity

/-! # Support restriction at selected times -/

open MeasureTheory ProbabilityTheory Set Function Filter Metric
open scoped ENNReal NNReal Topology

universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I)

private noncomputable def selectedSupportSlice (A : Set ℝ) (t : I) : Set (F.Slice t) := by
  classical
  exact if (t : ℝ) ∈ A then F.sliceSupport t else univ

private theorem isClosed_selectedSupportSlice (A : Set ℝ) (t : I) :
    IsClosed (F.selectedSupportSlice A t) := by
  classical
  by_cases ht : (t : ℝ) ∈ A
  · simpa only [selectedSupportSlice, ite_eq_left ht] using F.isClosed_sliceSupport t
  · simp only [selectedSupportSlice, ite_eq_right ht, isClosed_univ]

private theorem sliceSupport_subset_selectedSupportSlice (A : Set ℝ) (t : I) :
    F.sliceSupport t ⊆ F.selectedSupportSlice A t := by
  classical
  by_cases ht : (t : ℝ) ∈ A <;> simp [selectedSupportSlice, ht]

/-- Restrict exactly the selected times to intrinsic support and retain the full
original slices at all other times. -/
noncomputable def supportFlowOn (A : Set ℝ) : MetricFlow.{u} I :=
  F.restrictClosedSlices (F.selectedSupportSlice A)
    (F.isClosed_selectedSupportSlice A) (F.sliceSupport_subset_selectedSupportSlice A)

/-- Every selected-time support restriction has the original backward measures
under the canonical inclusion. -/
theorem supportFlowOn_map_kernel (A : Set ℝ) (s t : I) (hst : s ≤ t)
    (x : (F.supportFlowOn A).Slice t) :
    ((F.supportFlowOn A).kernel s t hst x).map Subtype.val = F.kernel s t hst x.val :=
  F.restrictClosedSlices_map_kernel (F.selectedSupportSlice A)
    (F.isClosed_selectedSupportSlice A) (F.sliceSupport_subset_selectedSupportSlice A)
    s t hst x

/-- The canonical inclusion into the original slice is isometric. -/
theorem supportFlowOn_isometry (A : Set ℝ) (t : I) :
    Isometry (Subtype.val : (F.supportFlowOn A).Slice t → F.Slice t) :=
  isometry_subtype_coe

/-- Inclusion of a selectively restricted slice is a measurable embedding. -/
theorem supportFlowOn_measurableEmbedding (A : Set ℝ) (t : I) :
    MeasurableEmbedding (Subtype.val : (F.supportFlowOn A).Slice t → F.Slice t) :=
  MeasurableEmbedding.subtype_coe (F.isClosed_selectedSupportSlice A t).measurableSet

/-- At every unselected time, inclusion is an isometric equivalence onto the
entire original slice, even if its intrinsic support is proper. -/
noncomputable def supportFlowOnSliceIsometry (A : Set ℝ) (t : I) (ht : (t : ℝ) ∉ A) :
    (F.supportFlowOn A).Slice t ≃ᵢ F.Slice t where
  toFun := Subtype.val
  invFun x := ⟨x, by simp [selectedSupportSlice, ht]⟩
  left_inv x := Subtype.ext rfl
  right_inv _ := rfl
  isometry_toFun := isometry_subtype_coe

/-- At a selected time, the new slice is canonically isometric to the intrinsic
support slice of the original flow. -/
noncomputable def supportFlowOnSupportIsometry (A : Set ℝ) (t : I) (ht : (t : ℝ) ∈ A) :
    (F.supportFlowOn A).Slice t ≃ᵢ F.supportFlow.Slice t where
  toFun x := ⟨x.val, by simpa only [selectedSupportSlice, ite_eq_left ht] using x.property⟩
  invFun x := ⟨x.val, by simpa only [selectedSupportSlice, ite_eq_left ht] using x.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  isometry_toFun := by intro x y; rfl

/-- The probability-valued kernel has the exact original ambient image. This
retains realizations in an ambient space without forcing the approximating
isometries to land inside the support. -/
theorem supportFlowOn_map_kernelProbability (A : Set ℝ) (s t : I) (hst : s ≤ t)
    (x : (F.supportFlowOn A).Slice t) :
    ((F.supportFlowOn A).kernelProbability s t hst x).map Subtype.val =
      F.kernelProbability s t hst x.val := by
  apply Subtype.ext
  exact F.supportFlowOn_map_kernel A s t hst x

/-- Selective support restriction preserves exactly the nonempty time slices. -/
theorem supportFlowOn_nonempty_iff (A : Set ℝ) (t : I) :
    Nonempty ((F.supportFlowOn A).Slice t) ↔ Nonempty (F.Slice t) := by
  refine ⟨fun ⟨x⟩ => ⟨x.val⟩, ?_⟩
  intro ht
  obtain ⟨x⟩ := (F.supportFlow_nonempty_iff t).mpr ht
  exact ⟨⟨x.val, F.sliceSupport_subset_selectedSupportSlice A t x.property⟩⟩

/-- Exact transport of original kernels between unselected times. -/
theorem supportFlowOn_map_kernel_of_not_mem (A : Set ℝ) (s t : I) (hst : s ≤ t)
    (hs : (s : ℝ) ∉ A) (ht : (t : ℝ) ∉ A) (x : F.Slice t) :
    (F.kernel s t hst x).map (F.supportFlowOnSliceIsometry A s hs).symm =
      (F.supportFlowOn A).kernel s t hst ((F.supportFlowOnSliceIsometry A t ht).symm x) := by
  apply (F.supportFlowOn_measurableEmbedding A s).map_injective
  exact (Measure.map_map measurable_subtype_coe
    (F.supportFlowOnSliceIsometry A s hs).symm.continuous.measurable).trans
      ((Measure.map_id).trans (F.supportFlowOn_map_kernel A s t hst
        ((F.supportFlowOnSliceIsometry A t ht).symm x)).symm)

/-- Selective support restriction preserves the extended variance of every pair
of backward rows exactly. -/
theorem supportFlowOn_metricVariance (A : Set ℝ) (s t : I) (hst : s ≤ t)
    (x y : (F.supportFlowOn A).Slice t) :
    metricVariance ((F.supportFlowOn A).kernel s t hst x)
        ((F.supportFlowOn A).kernel s t hst y) =
      metricVariance (F.kernel s t hst x.val) (F.kernel s t hst y.val) := by
  exact (metricVariance_map_isometry ((F.supportFlowOn A).kernel s t hst x)
    ((F.supportFlowOn A).kernel s t hst y) (F.supportFlowOn_isometry A s)).symm.trans
      (congrArg₂ metricVariance (F.supportFlowOn_map_kernel A s t hst x)
        (F.supportFlowOn_map_kernel A s t hst y))

/-- H-concentration survives selective support restriction with the same H. -/
theorem IsHConcentrated.supportFlowOn {H : ℝ≥0} (hF : F.IsHConcentrated H) (A : Set ℝ) :
    (F.supportFlowOn A).IsHConcentrated H := by
  intro s t hst x y
  exact (F.supportFlowOn_metricVariance A s t hst x y).le.trans (hF s t hst x.val y.val)

/-- Every selected slice has full intrinsic support in the constructed flow. -/
theorem supportFlowOn_sliceSupport (A : Set ℝ) (t : I) (ht : (t : ℝ) ∈ A) :
    (F.supportFlowOn A).sliceSupport t = univ := by
  apply F.restrictClosedSlices_sliceSupport (F.selectedSupportSlice A)
    (F.isClosed_selectedSupportSlice A) (F.sliceSupport_subset_selectedSupportSlice A) t
  simp only [selectedSupportSlice, ite_eq_left ht]

/-- Time continuity passes to support restriction at arbitrary selected times. -/
theorem IsTimeContinuousAt.supportFlowOn (A : Set ℝ) (t₀ : I)
    (hF : F.IsTimeContinuousAt t₀) : (F.supportFlowOn A).IsTimeContinuousAt t₀ :=
  IsTimeContinuousAt.restrictClosedSlices F (F.selectedSupportSlice A)
    (F.isClosed_selectedSupportSlice A) (F.sliceSupport_subset_selectedSupportSlice A) t₀ hF

/-- One-sided future continuity is retained when selected slices are restricted. -/
theorem IsFutureContinuousAt.supportFlowOn (A : Set ℝ) (t₀ : I)
    (hF : F.IsFutureContinuousAt t₀) : (F.supportFlowOn A).IsFutureContinuousAt t₀ :=
  IsFutureContinuousAt.restrictClosedSlices F (F.selectedSupportSlice A)
    (F.isClosed_selectedSupportSlice A) (F.sliceSupport_subset_selectedSupportSlice A) t₀ hF

/-- One-sided past continuity is retained when selected slices are restricted. -/
theorem IsPastContinuousAt.supportFlowOn (A : Set ℝ) (t₀ : I)
    (hF : F.IsPastContinuousAt t₀) : (F.supportFlowOn A).IsPastContinuousAt t₀ :=
  IsPastContinuousAt.restrictClosedSlices F (F.selectedSupportSlice A)
    (F.isClosed_selectedSupportSlice A) (F.sliceSupport_subset_selectedSupportSlice A) t₀ hF

end Bamler.MetricFlow
