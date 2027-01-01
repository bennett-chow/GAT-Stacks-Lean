/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.MeasureTheory.Measure.SupportClosedEmbedding

/-! # Recognition of the same pointed measure on its complete supports -/
noncomputable section
open Set MeasureTheory Topology Bamler Bamler.MetricFlow
open scoped ENNReal
namespace Bamler.MetricFlowPair
universe u
variable {I : Set ℝ} (P : MetricFlowPair.{u} I) {F : MetricFlow.{u} I} (μ : F.ConjugateHeatFlow)
  (j : ∀ t : P.times, P.flow.Slice t → F.Slice ⟨t, P.subset t.2⟩)
  (hj : ∀ t, Isometry (j t))
  (hμ : ∀ t, (P.conjugate.probability t : Measure _).map (j t) =
    (μ.probability ⟨t, P.subset t.2⟩ : Measure _))

include hj hμ in
/-- Full support and completeness determine the entire range of the slice
embedding from its pushforward probability. -/
theorem range_eq_support_of_pushed_probability (t : P.times) :
    range (j t) = (μ.probability ⟨t, P.subset t.2⟩ : Measure _).support := by
  rw [← hμ t, Measure.support_map_of_isClosedEmbedding _ (hj t).isClosedEmbedding,
    P.fullSupport, image_univ]

/-- The original complete slice maps isometrically onto the support, with
the original embedding as the map into the ambient slice. -/
def supportedSliceEquiv (t : P.times) :
    P.flow.Slice t ≃ᵢ (ofConjugateHeatFlowSupport μ).flow.Slice ⟨t, P.subset t.2⟩ := by
  let jr := j t
  have hr := range_eq_support_of_pushed_probability P μ j hj hμ t
  let k (x : P.flow.Slice t) : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨t, P.subset t.2⟩ :=
    ⟨jr x, by
      change j t x ∈ (μ.probability ⟨t, P.subset t.2⟩ : Measure _).support
      exact hr ▸ mem_range_self x⟩
  have hk : Isometry k := fun x y => hj t x y
  have hsur : Function.Surjective k := by
    intro z
    have hs : z.val ∈ (μ.probability ⟨t, P.subset t.2⟩ : Measure _).support := z.2
    have hz : z.val ∈ range (j t) := hr.symm ▸ hs
    obtain ⟨x,hx⟩ := hz
    exact ⟨x,Subtype.ext hx⟩
  exact ⟨Equiv.ofBijective k ⟨hk.injective,hsur⟩,hk⟩

@[simp] theorem supportedSliceEquiv_val (t : P.times) (x : P.flow.Slice t) :
    (supportedSliceEquiv P μ j hj hμ t x).val = j t x := rfl

/-- The measured isometry retains every original actual time if the exact
backward kernels push forward there. Extra times of the supported representative
have null complement by the defining axioms of the original pair. -/
def aeIsometry_of_pushed_rows
    (hk : ∀ (s t : P.times) (hst : s ≤ t) (x : P.flow.Slice t),
      (P.flow.kernel s t hst x).map (j s) =
        F.kernel ⟨s, P.subset s.2⟩ ⟨t, P.subset t.2⟩ hst (j t x)) :
    P.AEIsometry (ofConjugateHeatFlowSupport μ) where
  times := P.times
  subset_left := Subset.rfl
  subset_right := P.subset
  null_left := by simp
  null_right := P.null_compl
  iso :=
    { slice := supportedSliceEquiv P μ j hj hμ
      map_kernel := by
        intro s t hst x
        apply (μ.restrictSupport_measurableEmbedding ⟨s, P.subset s.2⟩).map_injective
        exact (Measure.map_map (μ.restrictSupport_measurableEmbedding ⟨s, P.subset s.2⟩).measurable
          (supportedSliceEquiv P μ j hj hμ s).continuous.measurable).trans
          ((hk s t hst x).trans (ofConjugateHeatFlowSupport_map_kernel μ _ _ hst
            (supportedSliceEquiv P μ j hj hμ t x)).symm) }
  map_probability s := by
    apply (μ.restrictSupport_measurableEmbedding ⟨s, P.subset s.2⟩).map_injective
    exact (Measure.map_map (μ.restrictSupport_measurableEmbedding ⟨s, P.subset s.2⟩).measurable
      (supportedSliceEquiv P μ j hj hμ s).continuous.measurable).trans
      ((hμ s).trans (ofConjugateHeatFlowSupport_map_probability μ _).symm)

end Bamler.MetricFlowPair
