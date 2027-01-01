/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PastKernelGaussian
import RicciFlow.Bamler.MetricFlow.IndexedConstructor
/-! # An actual flow on the old past and a new terminal slice
The positive-parameter law is upgraded by the indexed flow constructor. No
concentration is needed for existence; every concentration bound of F is retained.
This construction does not include the old future of the new terminal time.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.AdjoinTerminalEndpoint
variable {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ)
private def time : Option {t : I // (t : ℝ) < a} → ℝ
  | none => a
  | some t => t.1
private theorem time_injective : Function.Injective (time (I := I) a) := by
  intro s t h
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some t => exact False.elim ((ne_of_gt t.property) h)
  | some s =>
    cases t with
    | none => exact False.elim ((ne_of_lt s.property) h)
    | some t => exact congrArg some (Subtype.ext (Subtype.ext h))
private theorem range_time : Set.range (time (I := I) a) = {a} ∪ (I ∩ Iio a) := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    cases s with
    | none => exact Or.inl rfl
    | some s => exact Or.inr ⟨s.1.property, s.property⟩
  · rintro (rfl | ⟨hI, ha⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨⟨t, hI⟩, ha⟩, rfl⟩
private def Slice (X : Type u) : Option {t : I // (t : ℝ) < a} → Type u
  | none => X
  | some t => F.Slice t.1
private instance (X : Type u) [MetricSpace X] : ∀ t, MetricSpace (Slice F a X t)
  | none => inferInstanceAs (MetricSpace X)
  | some t => inferInstanceAs (MetricSpace (F.Slice t.1))
private instance (X : Type u) [MetricSpace X] [CompleteSpace X] :
    ∀ t, CompleteSpace (Slice F a X t)
  | none => inferInstanceAs (CompleteSpace X)
  | some t => inferInstanceAs (CompleteSpace (F.Slice t.1))
private instance (X : Type u) [MetricSpace X] [SeparableSpace X] :
    ∀ t, SeparableSpace (Slice F a X t)
  | none => inferInstanceAs (SeparableSpace X)
  | some t => inferInstanceAs (SeparableSpace (F.Slice t.1))
private instance (X : Type u) [MeasurableSpace X] : ∀ t, MeasurableSpace (Slice F a X t)
  | none => inferInstanceAs (MeasurableSpace X)
  | some t => inferInstanceAs (MeasurableSpace (F.Slice t.1))
private instance (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    ∀ t, BorelSpace (Slice F a X t)
  | none => inferInstanceAs (BorelSpace X)
  | some t => inferInstanceAs (BorelSpace (F.Slice t.1))
private noncomputable def kernel {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (K : PastKernelLimit F a X) :
    ∀ s t, time a s ≤ time a t → Kernel (Slice F a X t) (Slice F a X s)
  | none, none, _ => Kernel.id
  | none, some t, h => False.elim (not_le_of_gt t.property h)
  | some s, none, _ => K.kernel s
  | some s, some t, h => F.kernel s.1 t.1 h
private instance {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (K : PastKernelLimit F a X) :
    ∀ s t hst, IsMarkovKernel (kernel F a K s t hst)
  | none, none, _ => inferInstanceAs (IsMarkovKernel Kernel.id)
  | none, some t, h => False.elim (not_le_of_gt t.property h)
  | some s, none, _ => K.markov s
  | some s, some t, h => F.markov s.1 t.1 h
private theorem kernel_refl {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (K : PastKernelLimit F a X) :
    ∀ t, kernel F a K t t le_rfl = Kernel.id
  | none => rfl
  | some t => F.kernel_refl t.1
private theorem kernel_comp {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (K : PastKernelLimit F a X) :
    ∀ r s t (hrs : time a r ≤ time a s) (hst : time a s ≤ time a t),
      kernel F a K r s hrs ∘ₖ kernel F a K s t hst =
        kernel F a K r t (hrs.trans hst) := by
  intro r s t hrs hst
  cases r with
  | none =>
    cases s with
    | none =>
      cases t with
      | none => exact Kernel.id_comp _
      | some T => exact False.elim (not_le_of_gt T.property hst)
    | some S => exact False.elim (not_le_of_gt S.property hrs)
  | some R =>
    cases s with
    | none =>
      cases t with
      | none => exact Kernel.comp_id _
      | some T => exact False.elim (not_le_of_gt T.property hst)
    | some S =>
      cases t with
      | none => exact K.kernel_comp R S hrs
      | some T => exact F.kernel_comp R.1 S.1 T.1 hrs hst
private theorem kernel_restrictedGaussianLaw {X : Type u}
    [MetricSpace X] [MeasurableSpace X] (K : PastKernelLimit F a X) :
    ∀ s t (hst : time a s < time a t), ∀ τ : ℝ≥0, 0 < τ →
      ∀ f : Slice F a X s → ℝ, LipschitzWith (NNReal.sqrt τ)⁻¹ f →
        ∃ g : Slice F a X t → ℝ,
          LipschitzWith (NNReal.sqrt (Real.toNNReal (time a t - time a s) + τ))⁻¹ g ∧
          ∀ x, (∫ y, gaussianProfile (f y) ∂kernel F a K s t hst.le x) =
            gaussianProfile (g x) := by
  intro s t hst
  cases s with
  | none =>
    cases t with
    | none => exact False.elim ((lt_irrefl a) hst)
    | some T => exact False.elim (not_lt_of_ge T.property.le hst)
  | some S =>
    cases t with
    | none => exact K.restrictedGaussianLaw S
    | some T => exact F.restrictedGaussianLaw S.1 T.1 hst
end Bamler.MetricFlow.AdjoinTerminalEndpoint
namespace Bamler.MetricFlow.PastKernelLimit
/-- Simultaneously approximated kernels on a complete separable Borel source
produce an actual metric flow on that terminal slice and the old strict past.
Surjective slice isometries preserve all supplied and old kernels exactly.
The full Gaussian law holds by the metric-flow structure, and every original
concentration constant is retained. -/
theorem exists_terminal_endpoint_flow
    {I : Set ℝ} {F : MetricFlow.{u} I} {a : ℝ}
    {X : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (K : PastKernelLimit F a X) :
    ∃ G : MetricFlow.{u} ({a} ∪ (I ∩ Iio a)),
      (∀ H : ℝ≥0, F.IsHConcentrated H → G.IsHConcentrated H) ∧
      ∃ i₀ : X ≃ᵢ G.Slice ⟨a, Or.inl rfl⟩,
        ∃ i : ∀ S : {s : I // (s : ℝ) < a},
          F.Slice S.1 ≃ᵢ G.Slice ⟨S.1, Or.inr ⟨S.1.property, S.property⟩⟩,
          (∀ S x, (K.kernel S x).map (i S) =
            G.kernel ⟨S.1, Or.inr ⟨S.1.property, S.property⟩⟩
              ⟨a, Or.inl rfl⟩ S.property.le (i₀ x)) ∧
          ∀ S T (hST : S.1 ≤ T.1) x,
            (F.kernel S.1 T.1 hST x).map (i S) =
              G.kernel ⟨S.1, Or.inr ⟨S.1.property, S.property⟩⟩
                ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ hST (i T x) := by
  obtain ⟨G, i, hmap, hcon⟩ :=
    exists_of_indexed_restrictedGaussianLaw (AdjoinTerminalEndpoint.time (I := I) a)
      (AdjoinTerminalEndpoint.time_injective a) (AdjoinTerminalEndpoint.Slice F a X)
      (AdjoinTerminalEndpoint.kernel F a K) (AdjoinTerminalEndpoint.kernel_refl F a K)
      (AdjoinTerminalEndpoint.kernel_comp F a K)
      (AdjoinTerminalEndpoint.kernel_restrictedGaussianLaw F a K)
  have hG : ∀ H : ℝ≥0, F.IsHConcentrated H → G.IsHConcentrated H := by
    intro H hF
    apply (hcon H).mpr
    intro s t hst x y
    cases s with
    | none =>
      cases t with
      | none =>
        change metricVariance (Measure.dirac x) (Measure.dirac y) ≤
          edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * (a - a))
        simp
      | some T => exact False.elim (not_le_of_gt T.property hst)
    | some S =>
      cases t with
      | none => exact K.concentration hF S x y
      | some T => exact hF S.1 T.1 hst x y
  have hsub : {a} ∪ (I ∩ Iio a) ⊆ Set.range (AdjoinTerminalEndpoint.time (I := I) a) := by
    rw [AdjoinTerminalEndpoint.range_time]
  let G' := G.restrict hsub
  refine ⟨G', fun H hF s t hst x y => hG H hF _ _ hst x y, i none,
    (fun S => i (some S)), ?_, ?_⟩
  · intro S x
    exact hmap (some S) none S.property.le x
  · intro S T hST x
    exact hmap (some S) (some T) hST x
end Bamler.MetricFlow.PastKernelLimit
