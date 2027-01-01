/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelLimitExtension
import RicciFlow.Bamler.MetricFlow.KernelLimitBounds
/-! # Extending a cofinal family of limiting kernels to every later old time -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Actual weak limiting kernels on old terminal slices approaching a lower
time extend to all old terminal times strictly above it. The resulting family
reproduces, agrees with the given rows, has primal W1 convergence, spatial
contraction and sharp concentration. Compatibility is proved from weak limits. -/
theorem exists_future_kernel_extension
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    {a : ℝ} (r : ℕ → I) (ha : ∀ n, a ≤ (r n : ℝ))
    (s : ℕ → I) (hs : Tendsto (fun k => (s k : ℝ)) atTop (𝓝 a))
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (i : ∀ n, F.Slice (r n) → Z) (hi : ∀ n, Isometry (i n))
    (κ : ∀ k, Kernel (F.Slice (s k)) Z) [∀ k, IsMarkovKernel (κ k)]
    (hκ : ∀ k, ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ s k), ∀ x,
      Tendsto (fun n =>
        (F.kernelProbability (r (n + N)) (s k) (hN (n + N) (Nat.le_add_left N n)) x).map
          (i (n + N))) atTop (𝓝 ((κ k) x).toProbabilityMeasure)) :
    ∃ (K : ∀ T : {t : I // a < (t : ℝ)}, Kernel (F.Slice T.1) Z)
      (_ : ∀ T, IsMarkovKernel (K T)),
      (∀ T, LipschitzWith 1 (fun x =>
        WassersteinOne.ofProbabilityMeasure ((K T) x).toProbabilityMeasure) ∧
        (∀ x y, metricVariance ((K T) x) ((K T) y) ≤
          edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((T.1 : ℝ) - a))) ∧
        ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T.1), ∀ x,
          Tendsto (fun n => wassersteinOnePrimal
            ((F.kernelProbability (r (n + N)) T.1
              (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
            ((K T) x).toProbabilityMeasure) atTop (𝓝 0)) ∧
      (∀ S T (hST : S.1 ≤ T.1), K S ∘ₖ F.kernel S.1 T.1 hST = K T) ∧
      ∀ k (hk : a < (s k : ℝ)), K ⟨s k, hk⟩ = κ k := by
  classical
  have hex (T : {t : I // a < (t : ℝ)}) :
      ∃ (K : Kernel (F.Slice T.1) Z) (_ : IsMarkovKernel K),
        LipschitzWith 1 (fun x =>
          WassersteinOne.ofProbabilityMeasure (K x).toProbabilityMeasure) ∧
        (∀ x y, metricVariance (K x) (K y) ≤
          edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((T.1 : ℝ) - a))) ∧
        ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T.1), ∀ x,
          Tendsto (fun n => wassersteinOnePrimal
            ((F.kernelProbability (r (n + N)) T.1
              (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
            (K x).toProbabilityMeasure) atTop (𝓝 0) := by
    obtain ⟨k, hk⟩ := (hs.eventually (gt_mem_nhds T.property)).exists
    let K := κ k ∘ₖ F.kernel (s k) T.1 (le_of_lt hk)
    obtain ⟨N, hN, hlim⟩ := hκ k
    have hNT : ∀ n, N ≤ n → r n ≤ T.1 := fun n hn => (hN n hn).trans hk.le
    have hweak (x : F.Slice T.1) : Tendsto (fun n =>
        (F.kernelProbability (r (n + N)) T.1 (hNT (n + N) (Nat.le_add_left N n)) x).map
          (i (n + N))) atTop (𝓝 (K x).toProbabilityMeasure) :=
      F.tendsto_kernelProbability_map_comp_limit hk.le (fun n => r (n + N))
        (fun n => hN (n + N) (Nat.le_add_left N n)) (fun n => i (n + N))
        (fun n => (hi (n + N)).continuous.measurable) (κ k) hlim x
    have hb := F.kernel_limit_transport_bounds hF T.1 (fun n => r (n + N))
      (fun n => hNT (n + N) (Nat.le_add_left N n)) (fun n => ha (n + N))
      (fun n => i (n + N)) (fun n => hi (n + N)) K hweak
    exact ⟨K, inferInstance, hb.2.1, hb.2.2, N, hNT, hb.1⟩
  choose K hK hlim using hex
  refine ⟨K, hK, hlim, ?_, ?_⟩
  · intro S T hST
    apply F.kernel_limit_comp_of_tails hST r i
      (fun n => (hi n).continuous.measurable) (K S) (K T)
    · obtain ⟨N, hN, hS⟩ := (hlim S).2.2
      exact ⟨N, hN, fun x => tendsto_of_wassersteinOnePrimal_tendsto_zero (hS x)⟩
    · obtain ⟨N, hN, hT⟩ := (hlim T).2.2
      exact ⟨N, hN, fun x => tendsto_of_wassersteinOnePrimal_tendsto_zero (hT x)⟩
  · intro k hk
    have he := F.kernel_limit_comp_of_tails (S := s k) (T := s k) le_rfl r i
      (fun n => (hi n).continuous.measurable) (κ k) (K ⟨s k, hk⟩) (hκ k) (by
        obtain ⟨N, hN, hT⟩ := (hlim ⟨s k, hk⟩).2.2
        exact ⟨N, hN, fun x => tendsto_of_wassersteinOnePrimal_tendsto_zero (hT x)⟩)
    simpa only [F.kernel_refl, Kernel.comp_id] using he.symm
end Bamler.MetricFlow
