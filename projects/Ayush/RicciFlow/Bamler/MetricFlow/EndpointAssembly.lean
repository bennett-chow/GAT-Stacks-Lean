/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EndpointTransitionComposition
import RicciFlow.Bamler.MetricFlow.IndexedConstructor
/-! # Simultaneous assembly of all fixed supported endpoint systems -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow.EndpointAssembly
variable {I N : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0}
  (A : ∀ a : N, SupportedEndpointSystem F a H)
private abbrev time : I ⊕ N → ℝ
  | .inl t => t
  | .inr a => a
private theorem old_ne (hNI : Disjoint N I) (t : I) (a : N) : (t : ℝ) ≠ a := by
  intro h
  exact Set.disjoint_left.mp hNI a.property (h ▸ t.property)
private theorem new_lt (hNI : Disjoint N I) (a : N) (t : I) (h : (a : ℝ) ≤ t) :
    (a : ℝ) < t := lt_of_le_of_ne h (old_ne hNI t a).symm
private theorem old_lt (hNI : Disjoint N I) (t : I) (a : N) (h : (t : ℝ) ≤ a) :
    (t : ℝ) < a := lt_of_le_of_ne h (old_ne hNI t a)
private theorem time_injective (hNI : Disjoint N I) :
    Function.Injective (time (I := I) (N := N)) := by
  intro s t h
  cases s with
  | inl s =>
    cases t with
    | inl t => exact congrArg Sum.inl (Subtype.ext h)
    | inr t => exact False.elim (old_ne hNI s t h)
  | inr s =>
    cases t with
    | inl t => exact False.elim (old_ne hNI t s h.symm)
    | inr t => exact congrArg Sum.inr (Subtype.ext h)
private theorem range_time : Set.range (time (I := I) (N := N)) = I ∪ N := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    cases s with
    | inl s => exact Or.inl s.property
    | inr a => exact Or.inr a.property
  · rintro (hI | hN)
    · exact ⟨Sum.inl ⟨t, hI⟩, rfl⟩
    · exact ⟨Sum.inr ⟨t, hN⟩, rfl⟩
private abbrev Slice : I ⊕ N → Type u
  | .inl t => F.Slice t
  | .inr a => (A a).Slice
private instance : ∀ t, MetricSpace (Slice F A t)
  | .inl t => inferInstanceAs (MetricSpace (F.Slice t))
  | .inr a => inferInstanceAs (MetricSpace (A a).Slice)
private instance : ∀ t, CompleteSpace (Slice F A t)
  | .inl t => inferInstanceAs (CompleteSpace (F.Slice t))
  | .inr a => inferInstanceAs (CompleteSpace (A a).Slice)
private instance : ∀ t, SeparableSpace (Slice F A t)
  | .inl t => inferInstanceAs (SeparableSpace (F.Slice t))
  | .inr a => inferInstanceAs (SeparableSpace (A a).Slice)
private instance : ∀ t, MeasurableSpace (Slice F A t)
  | .inl t => inferInstanceAs (MeasurableSpace (F.Slice t))
  | .inr a => inferInstanceAs (MeasurableSpace (A a).Slice)
private instance : ∀ t, BorelSpace (Slice F A t)
  | .inl t => inferInstanceAs (BorelSpace (F.Slice t))
  | .inr a => inferInstanceAs (BorelSpace (A a).Slice)
private noncomputable def newKernel
    (K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab)
    (a b : N) (hab : (a : ℝ) ≤ b) : Kernel (A b).Slice (A a).Slice := by
  classical
  by_cases h : a = b
  · subst b
    exact Kernel.id
  · exact (K a b (lt_of_le_of_ne hab (fun he => h (Subtype.ext he)))).kernel
private noncomputable def kernel (hNI : Disjoint N I)
    (K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab) :
    ∀ s t, time s ≤ time t → Kernel (Slice F A t) (Slice F A s) := by
  intro s t h
  cases s with
  | inl s =>
    cases t with
    | inl t => exact F.kernel s t h
    | inr b => exact (A b).past.kernel ⟨s, old_lt hNI s b h⟩
  | inr a =>
    cases t with
    | inl t => exact (A a).incoming ⟨t, new_lt hNI a t h⟩
    | inr b => exact newKernel F A K a b h
private theorem newKernel_refl
    (K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab) (a : N) :
    newKernel F A K a a le_rfl = Kernel.id := by
  simp [newKernel]
private theorem newKernel_eq
    (K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab)
    (a b : N) (hab : (a : ℝ) < b) (hle : (a : ℝ) ≤ b) :
    newKernel F A K a b hle = (K a b hab).kernel := by
  have h : a ≠ b := fun he => (ne_of_lt hab) (congrArg Subtype.val he)
  simp only [newKernel, dite_eq_right h]
private instance newKernel_markov
    (K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab)
    (a b : N) (hle : (a : ℝ) ≤ b) : IsMarkovKernel (newKernel F A K a b hle) := by
  by_cases h : a = b
  · subst b
    rw [newKernel_refl]
    infer_instance
  · rw [newKernel_eq F A K a b (lt_of_le_of_ne hle (fun he => h (Subtype.ext he)))]
    exact (K a b _).markov
private instance kernel_markov (hNI : Disjoint N I)
    (K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab) :
    ∀ s t hst, IsMarkovKernel (kernel F A hNI K s t hst)
  | .inl s, .inl t, h => F.markov s t h
  | .inl s, .inr b, h => (A b).past.markov ⟨s, old_lt hNI s b h⟩
  | .inr a, .inl t, h => (A a).incoming_markov ⟨t, new_lt hNI a t h⟩
  | .inr a, .inr b, h => newKernel_markov F A K a b h
private theorem kernel_refl (hNI : Disjoint N I)
    (K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab) :
    ∀ t, kernel F A hNI K t t le_rfl = Kernel.id
  | .inl t => F.kernel_refl t
  | .inr a => newKernel_refl F A K a
private theorem kernel_comp_old (hNI : Disjoint N I)
    (K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab)
    (R : I) (s t : I ⊕ N) (hrs' : (R : ℝ) < time s) (hst' : time s < time t) :
    kernel F A hNI K (.inl R) s hrs'.le ∘ₖ kernel F A hNI K s t hst'.le =
      kernel F A hNI K (.inl R) t (hrs'.le.trans hst'.le) := by
  have hrs := hrs'.le
  have hst := hst'.le
  cases s with
  | inl S =>
    cases t with
    | inl T => exact F.kernel_comp R S T hrs hst
    | inr c => exact (A c).past.kernel_comp ⟨R, hrs'.trans hst'⟩ ⟨S, hst'⟩ hrs
  | inr b =>
    cases t with
    | inl T => exact (A b).past_comp_incoming ⟨R, hrs'⟩ ⟨T, hst'⟩
    | inr c =>
      change (A b).past.kernel _ ∘ₖ newKernel F A K b c hst = _
      rw [newKernel_eq F A K b c hst']
      exact (K b c hst').past_comp ⟨R, hrs'⟩
private theorem kernel_comp_new (hNI : Disjoint N I)
    (K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab)
    (a : N) (s t : I ⊕ N) (hrs' : (a : ℝ) < time s) (hst' : time s < time t) :
    kernel F A hNI K (.inr a) s hrs'.le ∘ₖ kernel F A hNI K s t hst'.le =
      kernel F A hNI K (.inr a) t (hrs'.le.trans hst'.le) := by
  have hrs := hrs'.le
  have hst := hst'.le
  cases s with
  | inl S =>
    cases t with
    | inl T => exact (A a).incoming_comp ⟨S, hrs'⟩ ⟨T, hrs'.trans hst'⟩ hst
    | inr c =>
      change (A a).incoming ⟨S, hrs'⟩ ∘ₖ (A c).past.kernel ⟨S, hst'⟩ =
        newKernel F A K a c (hrs.trans hst)
      rw [newKernel_eq F A K a c (hrs'.trans hst')]
      exact (K a c (hrs'.trans hst')).incoming_comp_past S hrs' hst'
  | inr b =>
    cases t with
    | inl T =>
      change newKernel F A K a b hrs ∘ₖ (A b).incoming ⟨T, hst'⟩ =
        (A a).incoming ⟨T, hrs'.trans hst'⟩
      rw [newKernel_eq F A K a b hrs']
      exact (K a b hrs').incoming ⟨T, hst'⟩
    | inr c =>
      change newKernel F A K a b hrs ∘ₖ newKernel F A K b c hst =
        newKernel F A K a c (hrs.trans hst)
      rw [newKernel_eq F A K a b hrs', newKernel_eq F A K b c hst',
        newKernel_eq F A K a c (hrs'.trans hst')]
      exact (K a b hrs').comp_eq (K b c hst') (K a c (hrs'.trans hst'))
private theorem kernel_comp (hNI : Disjoint N I)
    (K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab) :
    ∀ r s t (hrs : time r ≤ time s) (hst : time s ≤ time t),
      kernel F A hNI K r s hrs ∘ₖ kernel F A hNI K s t hst =
        kernel F A hNI K r t (hrs.trans hst) := by
  intro r s t hrs hst
  by_cases h : r = s
  · subst s
    rw [kernel_refl, Kernel.id_comp]
  by_cases h' : s = t
  · subst t
    rw [kernel_refl, Kernel.comp_id]
  have hrs' : time r < time s :=
    lt_of_le_of_ne hrs (fun he => h (time_injective hNI he))
  have hst' : time s < time t :=
    lt_of_le_of_ne hst (fun he => h' (time_injective hNI he))
  cases r with
  | inl R => exact kernel_comp_old F A hNI K R s t hrs' hst'
  | inr a => exact kernel_comp_new F A hNI K a s t hrs' hst'
private theorem kernel_gaussian (hNI : Disjoint N I)
    (K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab) :
    ∀ s t (hst : time s < time t), ∀ τ : ℝ≥0, 0 < τ →
      ∀ f : Slice F A s → ℝ, LipschitzWith (NNReal.sqrt τ)⁻¹ f →
        ∃ g : Slice F A t → ℝ,
          LipschitzWith (NNReal.sqrt (Real.toNNReal (time t - time s) + τ))⁻¹ g ∧
          ∀ x, (∫ y, gaussianProfile (f y) ∂kernel F A hNI K s t hst.le x) =
            gaussianProfile (g x) := by
  intro s t hst
  cases s with
  | inl S =>
    cases t with
    | inl T => exact F.restrictedGaussianLaw S T hst
    | inr b => exact (A b).past.restrictedGaussianLaw ⟨S, hst⟩
  | inr a =>
    cases t with
    | inl T => exact (A a).incoming_gaussian ⟨T, hst⟩
    | inr b =>
      simp only [kernel, newKernel_eq F A K a b hst]
      exact (K a b hst).gaussian
private theorem kernel_concentration (hF : F.IsHConcentrated H) (hNI : Disjoint N I)
    (K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab) :
    ∀ s t (hst : time s ≤ time t) (x y : Slice F A t),
      metricVariance (kernel F A hNI K s t hst x) (kernel F A hNI K s t hst y) ≤
        edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * (time t - time s)) := by
  intro s t hst x y
  by_cases h : s = t
  · subst t
    rw [kernel_refl]
    simp [Kernel.id_apply]
  have hst' : time s < time t :=
    lt_of_le_of_ne hst (fun he => h (time_injective hNI he))
  cases s with
  | inl S =>
    cases t with
    | inl T => exact hF S T hst x y
    | inr b => exact (A b).past.concentration hF ⟨S, hst'⟩ x y
  | inr a =>
    cases t with
    | inl T => exact (A a).incoming_concentration ⟨T, hst'⟩ x y
    | inr b =>
      simp only [kernel, newKernel_eq F A K a b hst']
      exact (K a b hst').concentration x y
end Bamler.MetricFlow.EndpointAssembly
namespace Bamler.MetricFlow
/-- Simultaneously realize all fixed endpoint systems in one actual metric flow.
The pair transitions are constructed after the systems are fixed, and every old,
incoming, outgoing and new-to-new kernel is preserved. -/
theorem exists_extension_of_supportedEndpointSystems
    {I N : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hNI : Disjoint N I) (A : ∀ a : N, SupportedEndpointSystem F a H) :
    ∃ K : ∀ a b : N, (hab : (a : ℝ) < b) → (A a).Transition (A b) hab,
    ∃ P : MetricFlow.{u} (I ∪ N), P.IsHConcentrated H ∧
    ∃ f : FlowIsometricEmbedding F P (fun _ ht => Or.inl ht),
    ∃ j : ∀ a : N, (A a).Slice ≃ᵢ P.Slice ⟨a, Or.inr a.property⟩,
      (∀ (a : N) (U : {t : I // (a : ℝ) < (t : ℝ)}) z,
        ((A a).incoming U z).map (j a) =
          P.kernel ⟨a, Or.inr a.property⟩ ⟨U.1, Or.inl U.1.property⟩ U.property.le
            (f.slice U.1 z)) ∧
      (∀ (a : N) (S : {s : I // (s : ℝ) < a}) x,
        ((A a).past.kernel S x).map (f.slice S.1) =
          P.kernel ⟨S.1, Or.inl S.1.property⟩ ⟨a, Or.inr a.property⟩ S.property.le (j a x)) ∧
      (∀ (a b : N) (hab : (a : ℝ) < b) x,
        ((K a b hab).kernel x).map (j a) =
          P.kernel ⟨a, Or.inr a.property⟩ ⟨b, Or.inr b.property⟩ hab.le (j b x)) := by
  classical
  let K (a b : N) (hab : (a : ℝ) < b) : (A a).Transition (A b) hab :=
    Classical.choice ((A a).exists_transition (A b) hab)
  obtain ⟨G, i, hmap, hcon⟩ := exists_of_indexed_restrictedGaussianLaw
    (EndpointAssembly.time (I := I) (N := N)) (EndpointAssembly.time_injective hNI)
    (EndpointAssembly.Slice F A) (EndpointAssembly.kernel F A hNI K)
    (EndpointAssembly.kernel_refl F A hNI K) (EndpointAssembly.kernel_comp F A hNI K)
    (EndpointAssembly.kernel_gaussian F A hNI K)
  have hG : G.IsHConcentrated H :=
    (hcon H).mpr (EndpointAssembly.kernel_concentration F A hF hNI K)
  have hsub : I ∪ N ⊆ Set.range (EndpointAssembly.time (I := I) (N := N)) := by
    rw [EndpointAssembly.range_time]
  let P := G.restrict hsub
  let f : FlowIsometricEmbedding F P (fun _ ht => Or.inl ht) :=
    ⟨(fun T => i (.inl T)), fun S T hST x => hmap (.inl S) (.inl T) hST x⟩
  refine ⟨K, P, hG.restrict G hsub, f, (fun a => i (.inr a)), ?_, ?_, ?_⟩
  · intro a U z
    exact hmap (.inr a) (.inl U.1) U.property.le z
  · intro a S x
    exact hmap (.inl S.1) (.inr a) S.property.le x
  · intro a b hab x
    have hh := hmap (.inr a) (.inr b) hab.le x
    simp only [EndpointAssembly.kernel, EndpointAssembly.newKernel_eq F A K a b hab] at hh
    exact hh
end Bamler.MetricFlow
