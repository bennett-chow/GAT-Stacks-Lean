/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.IndexedConstructor
/-! # Adjoining an ambient past endpoint
This constructs a metric flow on the new endpoint and old strictly future times from
compatible limiting kernels. It does not restrict the ambient slice to its intrinsic
support or assert the future-continuity clause of a future completion.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.AdjoinPastEndpoint
variable {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ)
private def time : Option {t : I // a < (t : ℝ)} → ℝ
  | none => a
  | some t => t.1
private theorem time_injective : Function.Injective (time (I := I) a) := by
  intro s t h
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some t => exact False.elim ((ne_of_lt t.property) h)
  | some s =>
    cases t with
    | none => exact False.elim ((ne_of_gt s.property) h)
    | some t => exact congrArg some (Subtype.ext (Subtype.ext h))
private theorem range_time : Set.range (time (I := I) a) = {a} ∪ (I ∩ Ioi a) := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    cases s with
    | none => exact Or.inl rfl
    | some s => exact Or.inr ⟨s.1.property, s.property⟩
  · rintro (rfl | ⟨hI, ha⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨⟨t, hI⟩, ha⟩, rfl⟩
private def Slice (Z : Type u) : Option {t : I // a < (t : ℝ)} → Type u
  | none => Z
  | some t => F.Slice t.1
private instance (Z : Type u) [MetricSpace Z] : ∀ t, MetricSpace (Slice F a Z t)
  | none => inferInstanceAs (MetricSpace Z)
  | some t => inferInstanceAs (MetricSpace (F.Slice t.1))
private instance (Z : Type u) [MetricSpace Z] [CompleteSpace Z] :
    ∀ t, CompleteSpace (Slice F a Z t)
  | none => inferInstanceAs (CompleteSpace Z)
  | some t => inferInstanceAs (CompleteSpace (F.Slice t.1))
private instance (Z : Type u) [MetricSpace Z] [SeparableSpace Z] :
    ∀ t, SeparableSpace (Slice F a Z t)
  | none => inferInstanceAs (SeparableSpace Z)
  | some t => inferInstanceAs (SeparableSpace (F.Slice t.1))
private instance (Z : Type u) [MeasurableSpace Z] : ∀ t, MeasurableSpace (Slice F a Z t)
  | none => inferInstanceAs (MeasurableSpace Z)
  | some t => inferInstanceAs (MeasurableSpace (F.Slice t.1))
private instance (Z : Type u) [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] :
    ∀ t, BorelSpace (Slice F a Z t)
  | none => inferInstanceAs (BorelSpace Z)
  | some t => inferInstanceAs (BorelSpace (F.Slice t.1))
private noncomputable def kernel {Z : Type u} [MeasurableSpace Z]
    (K : ∀ T : {t : I // a < (t : ℝ)}, Kernel (F.Slice T.1) Z) :
    ∀ s t, time a s ≤ time a t → Kernel (Slice F a Z t) (Slice F a Z s)
  | none, none, _ => Kernel.id
  | none, some t, _ => K t
  | some s, none, h => False.elim (not_le_of_gt s.property h)
  | some s, some t, h => F.kernel s.1 t.1 h
private instance {Z : Type u} [MeasurableSpace Z]
    (K : ∀ T : {t : I // a < (t : ℝ)}, Kernel (F.Slice T.1) Z)
    [∀ T, IsMarkovKernel (K T)] :
    ∀ s t hst, IsMarkovKernel (kernel F a K s t hst)
  | none, none, _ => inferInstanceAs (IsMarkovKernel Kernel.id)
  | none, some t, _ => inferInstanceAs (IsMarkovKernel (K t))
  | some s, none, h => False.elim (not_le_of_gt s.property h)
  | some s, some t, h => F.markov s.1 t.1 h
private theorem kernel_refl {Z : Type u} [MeasurableSpace Z]
    (K : ∀ T : {t : I // a < (t : ℝ)}, Kernel (F.Slice T.1) Z) :
    ∀ t, kernel F a K t t le_rfl = Kernel.id
  | none => rfl
  | some t => F.kernel_refl t.1
private theorem kernel_comp {Z : Type u} [MeasurableSpace Z]
    (K : ∀ T : {t : I // a < (t : ℝ)}, Kernel (F.Slice T.1) Z)
    (hK : ∀ S T (hST : S.1 ≤ T.1), K S ∘ₖ F.kernel S.1 T.1 hST = K T) :
    ∀ r s t (hrs : time a r ≤ time a s) (hst : time a s ≤ time a t),
      kernel F a K r s hrs ∘ₖ kernel F a K s t hst =
        kernel F a K r t (hrs.trans hst) := by
  intro r s t hrs hst
  cases r with
  | none =>
    cases s with
    | none =>
      cases t <;> exact Kernel.id_comp _
    | some S =>
      cases t with
      | none => exact False.elim (not_le_of_gt S.property hst)
      | some T => exact hK S T hst
  | some R =>
    cases s with
    | none => exact False.elim (not_le_of_gt R.property hrs)
    | some S =>
      cases t with
      | none => exact False.elim (not_le_of_gt S.property hst)
      | some T => exact F.kernel_comp R.1 S.1 T.1 hrs hst
end Bamler.MetricFlow.AdjoinPastEndpoint
namespace Bamler.MetricFlow.AdjoinPastEndpoint
private theorem kernel_restrictedGaussianLaw {I : Set ℝ} (F : MetricFlow.{u} I)
    (a : ℝ) {Z : Type u} [MetricSpace Z] [MeasurableSpace Z]
    (K : ∀ T : {t : I // a < (t : ℝ)}, Kernel (F.Slice T.1) Z)
    (hgauss : ∀ T (τ : ℝ≥0), 0 < τ → ∀ f : Z → ℝ,
      LipschitzWith (NNReal.sqrt τ)⁻¹ f →
      ∃ g : F.Slice T.1 → ℝ,
        LipschitzWith (NNReal.sqrt (Real.toNNReal ((T.1 : ℝ) - a) + τ))⁻¹ g ∧
        ∀ x, (∫ z, gaussianProfile (f z) ∂K T x) = gaussianProfile (g x)) :
    ∀ s t (hst : time a s < time a t), ∀ τ : ℝ≥0, 0 < τ →
      ∀ f : Slice F a Z s → ℝ, LipschitzWith (NNReal.sqrt τ)⁻¹ f →
        ∃ g : Slice F a Z t → ℝ,
          LipschitzWith (NNReal.sqrt (Real.toNNReal (time a t - time a s) + τ))⁻¹ g ∧
          ∀ x, (∫ y, gaussianProfile (f y) ∂kernel F a K s t hst.le x) =
            gaussianProfile (g x) := by
  intro s t hst
  cases s with
  | none =>
    cases t with
    | none => exact False.elim ((lt_irrefl a) hst)
    | some T => exact hgauss T
  | some S =>
    cases t with
    | none => exact False.elim (not_lt_of_ge S.property.le hst)
    | some T => exact F.restrictedGaussianLaw S.1 T.1 hst
end Bamler.MetricFlow.AdjoinPastEndpoint
namespace Bamler.MetricFlow
/-- Adjoin a complete ambient space at a past endpoint using the supplied compatible
Gaussian-regularizing Markov kernels. All original strictly future slices and kernels are
preserved by explicit isometries, and the concentration constant is unchanged. The new
slice is the whole ambient space; this statement does not assert intrinsic full support
or future continuity. -/
theorem exists_adjoin_past_endpoint
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (a : ℝ) {Z : Type u} [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (K : ∀ T : {t : I // a < (t : ℝ)}, Kernel (F.Slice T.1) Z)
    [∀ T, IsMarkovKernel (K T)]
    (hcomp : ∀ S T (hST : S.1 ≤ T.1), K S ∘ₖ F.kernel S.1 T.1 hST = K T)
    (hvar : ∀ T x y, metricVariance (K T x) (K T y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((T.1 : ℝ) - a)))
    (hgauss : ∀ T (τ : ℝ≥0), 0 < τ → ∀ f : Z → ℝ,
      LipschitzWith (NNReal.sqrt τ)⁻¹ f →
      ∃ g : F.Slice T.1 → ℝ,
        LipschitzWith (NNReal.sqrt (Real.toNNReal ((T.1 : ℝ) - a) + τ))⁻¹ g ∧
        ∀ x, (∫ z, gaussianProfile (f z) ∂K T x) = gaussianProfile (g x)) :
    ∃ G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)), G.IsHConcentrated H ∧
      ∃ i₀ : Z ≃ᵢ G.Slice ⟨a, Or.inl rfl⟩,
        ∃ i : ∀ T : {t : I // a < (t : ℝ)},
          F.Slice T.1 ≃ᵢ G.Slice ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩,
          (∀ T x, (K T x).map i₀ =
            G.kernel ⟨a, Or.inl rfl⟩
              ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property.le (i T x)) ∧
          ∀ S T (hST : S.1 ≤ T.1) x,
            (F.kernel S.1 T.1 hST x).map (i S) =
              G.kernel ⟨S.1, Or.inr ⟨S.1.property, S.property⟩⟩
                ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ hST (i T x) := by
  obtain ⟨G, i, hmap, hcon⟩ :=
    exists_of_indexed_restrictedGaussianLaw (AdjoinPastEndpoint.time (I := I) a)
      (AdjoinPastEndpoint.time_injective a) (AdjoinPastEndpoint.Slice F a Z)
      (AdjoinPastEndpoint.kernel F a K) (AdjoinPastEndpoint.kernel_refl F a K)
      (AdjoinPastEndpoint.kernel_comp F a K hcomp)
      (AdjoinPastEndpoint.kernel_restrictedGaussianLaw F a K hgauss)
  have hG : G.IsHConcentrated H := by
    apply (hcon H).mpr
    intro s t hst x y
    cases s with
    | none =>
      cases t with
      | none =>
        change metricVariance (Measure.dirac x) (Measure.dirac y) ≤
          edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * (a - a))
        simp
      | some T => exact hvar T x y
    | some S =>
      cases t with
      | none => exact False.elim (not_le_of_gt S.property hst)
      | some T => exact hF S.1 T.1 hst x y
  have hsub : {a} ∪ (I ∩ Ioi a) ⊆ Set.range (AdjoinPastEndpoint.time (I := I) a) := by
    rw [AdjoinPastEndpoint.range_time]
  let G' := G.restrict hsub
  refine ⟨G', fun s t hst x y => hG _ _ hst x y, i none,
    (fun T => i (some T)), ?_, ?_⟩
  · intro T x
    exact hmap none (some T) T.property.le x
  · intro S T hST x
    exact hmap (some S) (some T) hST x
end Bamler.MetricFlow
