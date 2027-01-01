/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.IndexedConstructor
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.MetricFlow.TimeContinuity
import RicciFlow.Bamler.MetricFlow.Support
/-! # Simultaneously adjoining empty slices while retaining the whole old flow
Old and new time indices are disjoint. All original backward kernels are retained,
including those between times earlier than any newly inserted empty slice.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow.EmptyTimeExtension
variable {I J : Set ℝ} (F : MetricFlow.{u} I)
private def time : I ⊕ ↥(J \ I) → ℝ
  | .inl t => t
  | .inr t => t
private theorem time_injective : Function.Injective (time (I := I) (J := J)) := by
  intro s t h
  cases s with
  | inl s =>
    cases t with
    | inl t => exact congrArg Sum.inl (Subtype.ext h)
    | inr t =>
      change (s : ℝ) = (t : ℝ) at h
      exact False.elim (t.property.2 (h ▸ s.property))
  | inr s =>
    cases t with
    | inl t =>
      change (s : ℝ) = (t : ℝ) at h
      exact False.elim (s.property.2 (h.symm ▸ t.property))
    | inr t => exact congrArg Sum.inr (Subtype.ext h)
private theorem range_time (hIJ : I ⊆ J) : Set.range (time (I := I) (J := J)) = J := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    cases s with
    | inl s => exact hIJ s.property
    | inr s => exact s.property.1
  · intro ht
    by_cases h : t ∈ I
    · exact ⟨.inl ⟨t, h⟩, rfl⟩
    · exact ⟨.inr ⟨t, ht, h⟩, rfl⟩
private def Slice (Z : Type u) : I ⊕ ↥(J \ I) → Type u
  | .inl t => F.Slice t
  | .inr _ => Z
private instance (Z : Type u) [MetricSpace Z] : ∀ t, MetricSpace (Slice (J := J) F Z t)
  | .inl t => inferInstanceAs (MetricSpace (F.Slice t))
  | .inr _ => inferInstanceAs (MetricSpace Z)
private instance (Z : Type u) [MetricSpace Z] [CompleteSpace Z] :
    ∀ t, CompleteSpace (Slice (J := J) F Z t)
  | .inl t => inferInstanceAs (CompleteSpace (F.Slice t))
  | .inr _ => inferInstanceAs (CompleteSpace Z)
private instance (Z : Type u) [MetricSpace Z] [SeparableSpace Z] :
    ∀ t, SeparableSpace (Slice (J := J) F Z t)
  | .inl t => inferInstanceAs (SeparableSpace (F.Slice t))
  | .inr _ => inferInstanceAs (SeparableSpace Z)
private instance (Z : Type u) [MeasurableSpace Z] : ∀ t, MeasurableSpace (Slice (J := J) F Z t)
  | .inl t => inferInstanceAs (MeasurableSpace (F.Slice t))
  | .inr _ => inferInstanceAs (MeasurableSpace Z)
private instance (Z : Type u) [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] :
    ∀ t, BorelSpace (Slice (J := J) F Z t)
  | .inl t => inferInstanceAs (BorelSpace (F.Slice t))
  | .inr _ => inferInstanceAs (BorelSpace Z)
private noncomputable def kernel (Z : Type u) [MeasurableSpace Z] :
    ∀ s t : I ⊕ ↥(J \ I), time s ≤ time t →
      Kernel (Slice F Z t) (Slice F Z s)
  | .inl s, .inl t, h => F.kernel s t h
  | .inl _, .inr _, _ => Kernel.const _ 0
  | .inr _, .inl _, _ => Kernel.const _ 0
  | .inr _, .inr _, _ => Kernel.id
private theorem old_empty_of_le
    (hEmpty : ∀ s ∈ J \ I, ∀ t : I, s < (t : ℝ) → IsEmpty (F.Slice t))
    (s : ↥(J \ I)) (t : I) (hst : (s : ℝ) ≤ (t : ℝ)) : IsEmpty (F.Slice t) :=
  hEmpty s s.property t (lt_of_le_of_ne hst (fun h => s.property.2 (h.symm ▸ t.property)))
private theorem kernel_markov
    (hEmpty : ∀ s ∈ J \ I, ∀ t : I, s < (t : ℝ) → IsEmpty (F.Slice t))
    (Z : Type u) [MeasurableSpace Z] [IsEmpty Z] :
    ∀ s t hst, IsMarkovKernel (kernel (J := J) F Z s t hst)
  | .inl s, .inl t, h => F.markov s t h
  | .inl _, .inr _, _ => ⟨fun x => isEmptyElim (show Z from x)⟩
  | .inr s, .inl t, h =>
    ⟨fun x => False.elim ((old_empty_of_le F hEmpty s t h).false x)⟩
  | .inr _, .inr _, _ => inferInstanceAs (IsMarkovKernel Kernel.id)
private theorem kernel_refl (Z : Type u) [MeasurableSpace Z] :
    ∀ t, kernel (J := J) F Z t t le_rfl = Kernel.id
  | .inl t => F.kernel_refl t
  | .inr _ => rfl
private theorem kernel_comp
    (hEmpty : ∀ s ∈ J \ I, ∀ t : I, s < (t : ℝ) → IsEmpty (F.Slice t))
    (Z : Type u) [MeasurableSpace Z] [IsEmpty Z] :
    ∀ r s t (hrs : time r ≤ time s) (hst : time s ≤ time t),
      kernel (J := J) F Z r s hrs ∘ₖ kernel F Z s t hst =
        kernel F Z r t (hrs.trans hst) := by
  intro r s t hrs hst
  cases t with
  | inr _ => exact Kernel.ext (fun x => isEmptyElim (show Z from x))
  | inl T =>
    cases r with
    | inr R =>
      exact Kernel.ext (fun x =>
        False.elim ((old_empty_of_le F hEmpty R T (hrs.trans hst)).false x))
    | inl R =>
      cases s with
      | inr S =>
        exact Kernel.ext (fun x =>
          False.elim ((old_empty_of_le F hEmpty S T hst).false x))
      | inl S => exact F.kernel_comp R S T hrs hst
private theorem kernel_gaussian
    (hEmpty : ∀ s ∈ J \ I, ∀ t : I, s < (t : ℝ) → IsEmpty (F.Slice t))
    (Z : Type u) [MetricSpace Z] [MeasurableSpace Z] [IsEmpty Z] :
    ∀ s t (hst : time s < time t), ∀ τ : ℝ≥0, 0 < τ →
      ∀ f : Slice (J := J) F Z s → ℝ, LipschitzWith (NNReal.sqrt τ)⁻¹ f →
        ∃ g : Slice F Z t → ℝ,
          LipschitzWith (NNReal.sqrt (Real.toNNReal (time t - time s) + τ))⁻¹ g ∧
          ∀ x, (∫ y, gaussianProfile (f y) ∂kernel F Z s t hst.le x) =
            gaussianProfile (g x) := by
  intro s t hst τ hτ f hf
  cases t with
  | inr _ => exact ⟨fun _ => 0, (LipschitzWith.const 0).weaken zero_le,
      fun x => isEmptyElim (show Z from x)⟩
  | inl T =>
    cases s with
    | inr S => exact ⟨fun _ => 0, (LipschitzWith.const 0).weaken zero_le,
        fun x => False.elim ((old_empty_of_le F hEmpty S T hst.le).false x)⟩
    | inl S => exact F.restrictedGaussianLaw S T hst τ hτ f hf
end Bamler.MetricFlow.EmptyTimeExtension
namespace Bamler.MetricFlow
/-- Extend to any larger time set by empty slices, provided no added time has a
nonempty strictly future old slice. Every original slice and kernel is preserved by
a flow isometric embedding, the concentration constant is unchanged, and all added
slices are empty, time continuous and equal to their intrinsic support. -/
theorem exists_extend_by_empty_slices
    {I J : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hIJ : I ⊆ J)
    (hEmpty : ∀ s ∈ J \ I, ∀ t : I, s < (t : ℝ) → IsEmpty (F.Slice t)) :
    ∃ G : MetricFlow.{u} J, G.IsHConcentrated H ∧
      Nonempty (FlowIsometricEmbedding F G hIJ) ∧
      ∀ t : J, (t : ℝ) ∉ I →
        IsEmpty (G.Slice t) ∧ G.IsTimeContinuousAt t ∧ G.sliceSupport t = univ := by
  let Z : Type u := ULift.{u} ↥(∅ : Set ℝ)
  have : CompleteSpace Z := by
    have : CompleteSpace ↥(∅ : Set ℝ) := isClosed_empty.completeSpace_coe
    infer_instance
  have : ∀ s t hst, IsMarkovKernel (EmptyTimeExtension.kernel (J := J) F Z s t hst) :=
    EmptyTimeExtension.kernel_markov F hEmpty Z
  obtain ⟨G, i, hmap, hcon⟩ :=
    exists_of_indexed_restrictedGaussianLaw (EmptyTimeExtension.time (I := I) (J := J))
      EmptyTimeExtension.time_injective (EmptyTimeExtension.Slice (J := J) F Z)
      (EmptyTimeExtension.kernel F Z) (EmptyTimeExtension.kernel_refl F Z)
      (EmptyTimeExtension.kernel_comp F hEmpty Z)
      (EmptyTimeExtension.kernel_gaussian F hEmpty Z)
  have hG : G.IsHConcentrated H := by
    apply (hcon H).mpr
    intro s t hst x y
    cases t with
    | inr _ => exact isEmptyElim (show Z from x)
    | inl T =>
      cases s with
      | inr S =>
        exact False.elim ((EmptyTimeExtension.old_empty_of_le F hEmpty S T hst).false x)
      | inl S => exact hF S T hst x y
  have hsub : J ⊆ Set.range (EmptyTimeExtension.time (I := I) (J := J)) := by
    rw [EmptyTimeExtension.range_time hIJ]
  let G' := G.restrict hsub
  have he : FlowIsometricEmbedding F G' hIJ :=
    ⟨(fun t => i (.inl t)), fun s t hst x => hmap (.inl s) (.inl t) hst x⟩
  refine ⟨G', (fun s t hst x y => hG _ _ hst x y), ⟨he⟩, ?_⟩
  intro t ht
  let q : ↥(J \ I) := ⟨t, t.property, ht⟩
  have hE : IsEmpty (G'.Slice t) := by
    have : IsEmpty (EmptyTimeExtension.Slice F Z (.inr q)) := inferInstanceAs (IsEmpty Z)
    exact (i (.inr q)).surjective.isEmpty
  refine ⟨hE, ?_, Set.eq_univ_of_forall (fun x => isEmptyElim x)⟩
  intro K hKJ htK μ _
  obtain ⟨x⟩ := (μ.probability ⟨t, htK⟩).nonempty
  exact isEmptyElim (show G'.Slice t from x)
end Bamler.MetricFlow

namespace Bamler.MetricFlow
/-- An extension with empty new slices exists exactly when no added time has a
nonempty strictly future old slice. Necessity uses Markov normalization and the
actual old-slice embedding, and sufficiency keeps the same concentration constant. -/
theorem exists_empty_time_extension_iff
    {I J : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hIJ : I ⊆ J) :
    (∃ G : MetricFlow.{u} J, G.IsHConcentrated H ∧
      Nonempty (FlowIsometricEmbedding F G hIJ) ∧
      ∀ t : J, (t : ℝ) ∉ I → IsEmpty (G.Slice t)) ↔
      ∀ s ∈ J \ I, ∀ t : I, s < (t : ℝ) → IsEmpty (F.Slice t) := by
  constructor
  · rintro ⟨G, _, ⟨e⟩, hnew⟩ s hs t hst
    refine ⟨fun x => ?_⟩
    have : IsEmpty (G.Slice ⟨s, hs.1⟩) := hnew ⟨s, hs.1⟩ hs.2
    obtain ⟨y⟩ := (G.kernelProbability ⟨s, hs.1⟩ ⟨t, hIJ t.property⟩ hst.le
      (e.slice t x)).nonempty
    exact IsEmpty.false y
  · intro h
    obtain ⟨G, hG, e, hnew⟩ := F.exists_extend_by_empty_slices hF hIJ h
    exact ⟨G, hG, e, fun t ht => (hnew t ht).1⟩

end Bamler.MetricFlow
