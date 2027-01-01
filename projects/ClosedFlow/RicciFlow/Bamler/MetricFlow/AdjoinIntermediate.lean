/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PastKernelGaussian
import RicciFlow.Bamler.MetricFlow.IndexedConstructor
import RicciFlow.Bamler.MetricFlow.NewIntermediateReproduction
/-! # An actual flow on the entire old time domain and one new intermediate slice -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.AdjoinIntermediate
variable {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ)
private def time : Option I → ℝ
  | none => a
  | some t => t
private theorem old_ne (haI : a ∉ I) (t : I) : (t : ℝ) ≠ a :=
  fun h => haI (h ▸ t.property)
private theorem a_lt (haI : a ∉ I) (t : I) (h : a ≤ (t : ℝ)) : a < (t : ℝ) :=
  lt_of_le_of_ne h (old_ne a haI t).symm
private theorem old_lt (haI : a ∉ I) (t : I) (h : (t : ℝ) ≤ a) : (t : ℝ) < a :=
  lt_of_le_of_ne h (old_ne a haI t)
private theorem time_injective (haI : a ∉ I) : Function.Injective (time (I := I) a) := by
  intro s t h
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some t => exact False.elim ((old_ne a haI t) h.symm)
  | some s =>
    cases t with
    | none => exact False.elim ((old_ne a haI s) h)
    | some t => exact congrArg some (Subtype.ext h)
private theorem range_time : Set.range (time (I := I) a) = {a} ∪ I := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    cases s with
    | none => exact Or.inl rfl
    | some s => exact Or.inr s.property
  · rintro (rfl | hI)
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨t, hI⟩, rfl⟩
private def Slice (X : Type u) : Option I → Type u
  | none => X
  | some t => F.Slice t
private instance (X : Type u) [MetricSpace X] : ∀ t, MetricSpace (Slice F X t)
  | none => inferInstanceAs (MetricSpace X)
  | some t => inferInstanceAs (MetricSpace (F.Slice t))
private instance (X : Type u) [MetricSpace X] [CompleteSpace X] :
    ∀ t, CompleteSpace (Slice F X t)
  | none => inferInstanceAs (CompleteSpace X)
  | some t => inferInstanceAs (CompleteSpace (F.Slice t))
private instance (X : Type u) [MetricSpace X] [SeparableSpace X] :
    ∀ t, SeparableSpace (Slice F X t)
  | none => inferInstanceAs (SeparableSpace X)
  | some t => inferInstanceAs (SeparableSpace (F.Slice t))
private instance (X : Type u) [MeasurableSpace X] : ∀ t, MeasurableSpace (Slice F X t)
  | none => inferInstanceAs (MeasurableSpace X)
  | some t => inferInstanceAs (MeasurableSpace (F.Slice t))
private instance (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    ∀ t, BorelSpace (Slice F X t)
  | none => inferInstanceAs (BorelSpace X)
  | some t => inferInstanceAs (BorelSpace (F.Slice t))
private noncomputable def kernel {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (haI : a ∉ I) (K : PastKernelLimit F a X)
    (β : ∀ U : {t : I // a < (t : ℝ)}, Kernel (F.Slice U.1) X) :
    ∀ s t, time a s ≤ time a t → Kernel (Slice F X t) (Slice F X s)
  | none, none, _ => Kernel.id
  | none, some t, h => β ⟨t, a_lt a haI t h⟩
  | some s, none, h => K.kernel ⟨s, old_lt a haI s h⟩
  | some s, some t, h => F.kernel s t h
private instance {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (haI : a ∉ I) (K : PastKernelLimit F a X)
    (β : ∀ U : {t : I // a < (t : ℝ)}, Kernel (F.Slice U.1) X)
    [∀ U, IsMarkovKernel (β U)] :
    ∀ s t hst, IsMarkovKernel (kernel F a haI K β s t hst)
  | none, none, _ => inferInstanceAs (IsMarkovKernel Kernel.id)
  | none, some t, h => inferInstanceAs (IsMarkovKernel (β ⟨t, a_lt a haI t h⟩))
  | some s, none, h => K.markov ⟨s, old_lt a haI s h⟩
  | some s, some t, h => F.markov s t h
private theorem kernel_refl {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (haI : a ∉ I) (K : PastKernelLimit F a X)
    (β : ∀ U : {t : I // a < (t : ℝ)}, Kernel (F.Slice U.1) X) :
    ∀ t, kernel F a haI K β t t le_rfl = Kernel.id
  | none => rfl
  | some t => F.kernel_refl t
private theorem kernel_comp {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (haI : a ∉ I) (K : PastKernelLimit F a X)
    (β : ∀ U : {t : I // a < (t : ℝ)}, Kernel (F.Slice U.1) X)
    (hβ : ∀ U V (hUV : U.1 ≤ V.1), β U ∘ₖ F.kernel U.1 V.1 hUV = β V)
    (hmix : ∀ (S : {s : I // (s : ℝ) < a}) (T : {t : I // a < (t : ℝ)}),
      K.kernel S ∘ₖ β T = F.kernel S.1 T.1 (S.property.trans T.property).le) :
    ∀ r s t (hrs : time a r ≤ time a s) (hst : time a s ≤ time a t),
      kernel F a haI K β r s hrs ∘ₖ kernel F a haI K β s t hst =
        kernel F a haI K β r t (hrs.trans hst) := by
  intro r s t hrs hst
  cases r with
  | none =>
    cases s with
    | none =>
      cases t with
      | none => exact Kernel.id_comp _
      | some T => exact Kernel.id_comp _
    | some S =>
      cases t with
      | none => exact False.elim ((old_ne a haI S) (le_antisymm hst hrs))
      | some T => exact hβ ⟨S, a_lt a haI S hrs⟩ ⟨T, a_lt a haI T (hrs.trans hst)⟩ hst
  | some R =>
    cases s with
    | none =>
      cases t with
      | none => exact Kernel.comp_id _
      | some T => exact hmix ⟨R, old_lt a haI R hrs⟩ ⟨T, a_lt a haI T hst⟩
    | some S =>
      cases t with
      | none =>
        exact K.kernel_comp ⟨R, old_lt a haI R (hrs.trans hst)⟩
          ⟨S, old_lt a haI S hst⟩ hrs
      | some T => exact F.kernel_comp R S T hrs hst
private theorem kernel_gaussian {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (haI : a ∉ I) (K : PastKernelLimit F a X)
    (β : ∀ U : {t : I // a < (t : ℝ)}, Kernel (F.Slice U.1) X)
    (hβ : ∀ T (τ : ℝ≥0), 0 < τ → ∀ f : X → ℝ,
      LipschitzWith (NNReal.sqrt τ)⁻¹ f →
      ∃ g : F.Slice T.1 → ℝ,
        LipschitzWith (NNReal.sqrt (Real.toNNReal ((T.1 : ℝ) - a) + τ))⁻¹ g ∧
        ∀ x, (∫ z, gaussianProfile (f z) ∂β T x) = gaussianProfile (g x)) :
    ∀ s t (hst : time a s < time a t), ∀ τ : ℝ≥0, 0 < τ →
      ∀ f : Slice F X s → ℝ, LipschitzWith (NNReal.sqrt τ)⁻¹ f →
        ∃ g : Slice F X t → ℝ,
          LipschitzWith (NNReal.sqrt (Real.toNNReal (time a t - time a s) + τ))⁻¹ g ∧
          ∀ x, (∫ y, gaussianProfile (f y) ∂kernel F a haI K β s t hst.le x) =
            gaussianProfile (g x) := by
  intro s t hst
  cases s with
  | none =>
    cases t with
    | none => exact False.elim ((lt_irrefl a) hst)
    | some T => exact hβ ⟨T, hst⟩
  | some S =>
    cases t with
    | none => exact K.restrictedGaussianLaw ⟨S, hst⟩
    | some T => exact F.restrictedGaussianLaw S T hst
end Bamler.MetricFlow.AdjoinIntermediate
namespace Bamler.MetricFlow.PastKernelLimit
/-- Actual incoming kernels with their old-future laws, positive-parameter Gaussian
regularization and the outgoing Dirac comparison join the simultaneous old-past
kernel data to an actual metric flow on all old times and one missing time.
Every old, incoming and outgoing kernel is preserved through surjective slice
isometries, and the original H is unchanged. Mixed reproduction is derived. -/
theorem exists_adjoin_intermediate
    {I : Set ℝ} {F : MetricFlow.{u} I} {a : ℝ}
    {X : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (K : PastKernelLimit F a X) {H : ℝ≥0} (hF : F.IsHConcentrated H) (haI : a ∉ I)
    (r : ℕ → I) (har : ∀ n, a < (r n : ℝ))
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (β : ∀ U : {t : I // a < (t : ℝ)}, Kernel (F.Slice U.1) X)
    [∀ U, IsMarkovKernel (β U)]
    (hβ : ∀ U V (hUV : U.1 ≤ V.1), β U ∘ₖ F.kernel U.1 V.1 hUV = β V)
    (hvar : ∀ T x y, metricVariance (β T x) (β T y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((T.1 : ℝ) - a)))
    (hgauss : ∀ T (τ : ℝ≥0), 0 < τ → ∀ f : X → ℝ,
      LipschitzWith (NNReal.sqrt τ)⁻¹ f →
      ∃ g : F.Slice T.1 → ℝ,
        LipschitzWith (NNReal.sqrt (Real.toNNReal ((T.1 : ℝ) - a) + τ))⁻¹ g ∧
        ∀ x, (∫ z, gaussianProfile (f z) ∂β T x) = gaussianProfile (g x))
    (hcross : ∀ (S : {s : I // (s : ℝ) < a}) (U : {t : I // a < (t : ℝ)})
        (z : F.Slice U.1) (x : X),
      wassersteinOnePrimal (F.kernelProbability S.1 U.1 (S.property.trans U.property).le z)
        (K.kernel S x).toProbabilityMeasure ≤
        wassersteinOnePrimal (β U z).toProbabilityMeasure (Measure.dirac x).toProbabilityMeasure) :
    ∃ G : MetricFlow.{u} ({a} ∪ I), G.IsHConcentrated H ∧
      ∃ i₀ : X ≃ᵢ G.Slice ⟨a, Or.inl rfl⟩,
        ∃ i : ∀ T : I, F.Slice T ≃ᵢ G.Slice ⟨T, Or.inr T.property⟩,
          (∀ S T (hST : S ≤ T) x,
            (F.kernel S T hST x).map (i S) =
              G.kernel ⟨S, Or.inr S.property⟩ ⟨T, Or.inr T.property⟩ hST (i T x)) ∧
          (∀ U x, (β U x).map i₀ =
            G.kernel ⟨a, Or.inl rfl⟩ ⟨U.1, Or.inr U.1.property⟩ U.property.le (i U.1 x)) ∧
          (∀ S x, (K.kernel S x).map (i S.1) =
            G.kernel ⟨S.1, Or.inr S.1.property⟩ ⟨a, Or.inl rfl⟩ S.property.le (i₀ x)) := by
  have hmix (S : {s : I // (s : ℝ) < a}) (T : {t : I // a < (t : ℝ)}) :
      K.kernel S ∘ₖ β T = F.kernel S.1 T.1 (S.property.trans T.property).le := by
    apply F.kernel_comp_of_new_intermediate a S.1 S.property r har hr β hβ
      (K.kernel S) (hcross S) H ?_ T
    intro U z
    simpa using hvar U z z
  obtain ⟨G, i, hmap, hcon⟩ :=
    exists_of_indexed_restrictedGaussianLaw (AdjoinIntermediate.time (I := I) a)
      (AdjoinIntermediate.time_injective a haI) (AdjoinIntermediate.Slice F X)
      (AdjoinIntermediate.kernel F a haI K β)
      (AdjoinIntermediate.kernel_refl F a haI K β)
      (AdjoinIntermediate.kernel_comp F a haI K β hβ hmix)
      (AdjoinIntermediate.kernel_gaussian F a haI K β hgauss)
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
      | some T => exact hvar ⟨T, AdjoinIntermediate.a_lt a haI T hst⟩ x y
    | some S =>
      cases t with
      | none => exact K.concentration hF ⟨S, AdjoinIntermediate.old_lt a haI S hst⟩ x y
      | some T => exact hF S T hst x y
  have hsub : {a} ∪ I ⊆ Set.range (AdjoinIntermediate.time (I := I) a) := by
    rw [AdjoinIntermediate.range_time]
  let G' := G.restrict hsub
  refine ⟨G', hG.restrict G hsub, i none, (fun T => i (some T)), ?_, ?_, ?_⟩
  · intro S T hST x
    exact hmap (some S) (some T) hST x
  · intro U x
    exact hmap none (some U.1) U.property.le x
  · intro S x
    exact hmap (some S.1) none S.property.le x
end Bamler.MetricFlow.PastKernelLimit
