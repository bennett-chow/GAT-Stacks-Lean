/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportRestriction
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.MetricFlow.ParabolicRescaling
import RicciFlow.MeasureTheory.Measure.SupportClosedEmbedding

/-!
# Intrinsic support under parabolic rescaling

The actual parabolic time order isomorphism and scaled slice identifications
transport intrinsic support, including slices with no nonempty future. The
rescaling is the existing metric flow construction, with its original kernels.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F : MetricFlow.{u} I) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)

/-- The actual scaled slice identification preserves membership in intrinsic
support. The empty-future convention is preserved as well. -/
theorem mem_sliceSupport_parabolicRescale_iff (s : parabolicTimes I c t₀)
    (x : F.Slice (parabolicPreTime s)) :
    F.parabolicRescaleEquiv c t₀ s x ∈ (F.parabolicRescale c t₀).sliceSupport s ↔
      x ∈ F.sliceSupport (parabolicPreTime s) := by
  by_cases hf : ∃ t : parabolicTimes I c t₀,
      s < t ∧ Nonempty (F.Slice (parabolicPreTime t))
  · obtain ⟨t, hst, ⟨y⟩⟩ := hf
    have hst' : parabolicPreTime s < parabolicPreTime t := parabolicPreTime_lt_iff.mpr hst
    rw [(F.parabolicRescale c t₀).sliceSupport_eq_kernel_support s t hst
      (F.parabolicRescaleEquiv c t₀ t y),
      F.sliceSupport_eq_kernel_support (parabolicPreTime s) (parabolicPreTime t) hst' y,
      F.parabolicRescale_kernel_apply c t₀ hst.le]
    have he : Topology.IsClosedEmbedding (F.parabolicRescaleEquiv c t₀ s) :=
      (ScaledMetric.homeomorph c (F.Slice (parabolicPreTime s))).isClosedEmbedding
    rw [Measure.support_map_of_isClosedEmbedding _ he]
    constructor
    · rintro ⟨z, hz, hzx⟩
      exact (F.parabolicRescaleEquiv c t₀ s).injective hzx ▸ hz
    · intro hx
      exact ⟨x, hx, rfl⟩
  · have hnew : ¬ ∃ t : parabolicTimes I c t₀,
        s < t ∧ Nonempty ((F.parabolicRescale c t₀).Slice t) := by
      rintro ⟨t, hst, ⟨y⟩⟩
      exact hf ⟨t, hst, ⟨y.val⟩⟩
    have hold : ¬ ∃ t : I,
        parabolicPreTime s < t ∧ Nonempty (F.Slice t) := by
      rintro ⟨t, hst, ht⟩
      obtain ⟨t', rfl⟩ := (parabolicTimeOrderIso I c t₀).symm.surjective t
      exact hf ⟨t', parabolicPreTime_lt_iff.mp hst, ht⟩
    rw [(F.parabolicRescale c t₀).sliceSupport_eq_univ_of_no_future_point s hnew,
      F.sliceSupport_eq_univ_of_no_future_point (parabolicPreTime s) hold]
    exact iff_of_true (mem_univ _) (mem_univ _)

/-- Intrinsic support is the exact image under the canonical scaled slice map. -/
theorem sliceSupport_parabolicRescale (s : parabolicTimes I c t₀) :
    (F.parabolicRescale c t₀).sliceSupport s =
      F.parabolicRescaleEquiv c t₀ s '' F.sliceSupport (parabolicPreTime s) := by
  ext y
  obtain ⟨x, rfl⟩ := (F.parabolicRescaleEquiv c t₀ s).surjective y
  constructor
  · intro hx
    exact ⟨x, (F.mem_sliceSupport_parabolicRescale_iff c t₀ s x).mp hx, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    have hzx' := (F.parabolicRescaleEquiv c t₀ s).injective hzx
    subst z
    exact (F.mem_sliceSupport_parabolicRescale_iff c t₀ s x).mpr hz

private noncomputable def supportParabolicRescaleSliceIsometry (s : parabolicTimes I c t₀) :
    (F.supportFlow.parabolicRescale c t₀).Slice s ≃ᵢ
      (F.parabolicRescale c t₀).supportFlow.Slice s where
  toFun x := ⟨F.parabolicRescaleEquiv c t₀ s x.val.val,
    (F.mem_sliceSupport_parabolicRescale_iff c t₀ s x.val.val).mpr x.val.property⟩
  invFun y := ScaledMetric.mk ⟨y.val.val,
    (F.mem_sliceSupport_parabolicRescale_iff c t₀ s y.val.val).mp y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

/-- Intrinsic-support restriction commutes with the actual parabolic rescaling
as a flow isometry, including the original rescaled transition kernels. -/
noncomputable def supportFlowParabolicRescaleIsometry :
    FlowIsometry (F.supportFlow.parabolicRescale c t₀)
      (F.parabolicRescale c t₀).supportFlow where
  slice := F.supportParabolicRescaleSliceIsometry c t₀
  map_kernel s t hst x := by
    obtain ⟨x, rfl⟩ := (F.supportFlow.parabolicRescaleEquiv c t₀ t).surjective x
    apply ((F.parabolicRescale c t₀).supportFlow_measurableEmbedding s).map_injective
    refine Eq.trans ?_ ((F.parabolicRescale c t₀).supportFlow_map_kernel s t hst _).symm
    refine Eq.trans ?_ (F.parabolicRescale_kernel_apply c t₀ hst x.val).symm
    have hsrc := congrArg
      (fun η : Measure ((F.supportFlow.parabolicRescale c t₀).Slice s) =>
        (η.map (F.supportParabolicRescaleSliceIsometry c t₀ s)).map Subtype.val)
      (F.supportFlow.parabolicRescale_kernel_apply c t₀ hst x)
    refine hsrc.trans ?_
    refine (Measure.map_map
      ((F.parabolicRescale c t₀).supportFlow_measurableEmbedding s).measurable
      (F.supportParabolicRescaleSliceIsometry c t₀ s).continuous.measurable).trans ?_
    refine (Measure.map_map
      (((F.parabolicRescale c t₀).supportFlow_measurableEmbedding s).measurable.comp
        (F.supportParabolicRescaleSliceIsometry c t₀ s).continuous.measurable)
      (F.supportFlow.parabolicRescaleEquiv c t₀ s).measurable).trans ?_
    change (F.supportFlow.kernel (parabolicPreTime s) (parabolicPreTime t)
        (parabolicPreTime_le_iff.mpr hst) x).map
          ((F.parabolicRescaleEquiv c t₀ s) ∘ Subtype.val) = _
    exact (Measure.map_map (F.parabolicRescaleEquiv c t₀ s).measurable
      (F.supportFlow_measurableEmbedding (parabolicPreTime s)).measurable).symm.trans
        (congrArg (fun η : Measure (F.Slice (parabolicPreTime s)) =>
          η.map (F.parabolicRescaleEquiv c t₀ s))
          (F.supportFlow_map_kernel (parabolicPreTime s) (parabolicPreTime t)
            (parabolicPreTime_le_iff.mpr hst) x))

/-- The comparison keeps the original point under the canonical scaling map. -/
theorem supportFlowParabolicRescaleIsometry_slice_coe (s : parabolicTimes I c t₀)
    (x : (F.supportFlow.parabolicRescale c t₀).Slice s) :
    ((F.supportFlowParabolicRescaleIsometry c t₀).slice s x).val =
      F.parabolicRescaleEquiv c t₀ s x.val.val := rfl

end Bamler.MetricFlow
