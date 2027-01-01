/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelAmbientSequence
import RicciFlow.Bamler.MetricFlow.FlowIsometry
/-! # Ambient realization along the original slices of an extension -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Along original slices, one ambient family realizes every original incoming
kernel in any concentrated future-continuous extension. -/
theorem FlowIsometricEmbedding.exists_future_kernel_ambient_sequence
    {J : Set ℝ} (F : MetricFlow.{u} I) (P : MetricFlow.{u} J)
    {H : ℝ≥0} (hP : P.IsHConcentrated H) (hIJ : I ⊆ J)
    (f : FlowIsometricEmbedding F P hIJ) {a : ℝ} (haJ : a ∈ J)
    (hc : P.IsFutureContinuousAt ⟨a, haJ⟩)
    (T₀ : I) (haT₀ : a < (T₀ : ℝ)) (w₀ : F.Slice T₀)
    (r : ℕ → I) (hr : ∀ n, a < (r n : ℝ))
    (hrlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a)) :
    ∃ e : ∀ n, Metric.CommonEmbedding (P.Slice ⟨a, haJ⟩) (F.Slice (r n)),
      ∀ (T : I) (haT : a < (T : ℝ)),
        ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T), ∀ w : F.Slice T,
          Tendsto (fun n => (e (n + N)).cost
            (P.kernelProbability ⟨a, haJ⟩ ⟨T, hIJ T.property⟩ haT.le (f.slice T w))
            (F.kernelProbability (r (n + N)) T (hN (n + N) (Nat.le_add_left N n)) w))
            atTop (𝓝 0) := by
  let j (t : I) : F.Slice t ≃ᵢ P.Slice ⟨t, hIJ t.property⟩ := f.slice t
  let r' (n : ℕ) : J := ⟨r n, hIJ (r n).property⟩
  obtain ⟨E, hE⟩ := hc.exists_kernel_ambient_sequence P hP ⟨a, haJ⟩
    ⟨T₀, hIJ T₀.property⟩ haT₀ (j T₀ w₀) r' hr hrlim
  let e (n : ℕ) : Metric.CommonEmbedding (P.Slice ⟨a, haJ⟩) (F.Slice (r n)) :=
    ⟨(E n).Space, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      (E n).left, (E n).right ∘ j (r n), (E n).isometry_left,
      (E n).isometry_right.comp (j (r n)).isometry⟩
  refine ⟨e, ?_⟩
  intro T haT
  obtain ⟨N, hN, hlim⟩ := hE ⟨T, hIJ T.property⟩ haT
  refine ⟨N, hN, ?_⟩
  intro w
  apply (hlim (j T w)).congr'
  apply Eventually.of_forall
  intro n
  let μ := F.kernelProbability (r (n + N)) T (hN (n + N) (Nat.le_add_left N n)) w
  have hm : μ.map (j (r (n + N))) =
      P.kernelProbability (r' (n + N)) ⟨T, hIJ T.property⟩
        (hN (n + N) (Nat.le_add_left N n)) (j T w) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact f.map_kernel (r (n + N)) T _ w
  change wassersteinOnePrimal _
      ((P.kernelProbability (r' (n + N)) ⟨T, hIJ T.property⟩ _ (j T w)).map
        (E (n + N)).right) =
    wassersteinOnePrimal _ (μ.map ((E (n + N)).right ∘ j (r (n + N))))
  rw [← hm, ProbabilityMeasure.map_map μ (E (n + N)).isometry_right.continuous.measurable
    (j (r (n + N))).continuous.measurable]
  rfl
end Bamler.MetricFlow
