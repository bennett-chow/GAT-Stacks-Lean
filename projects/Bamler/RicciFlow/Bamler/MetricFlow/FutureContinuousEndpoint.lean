/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureEndpointRealization
import RicciFlow.Bamler.MetricFlow.EndpointContinuity
import RicciFlow.Bamler.MetricFlow.KernelMixtureSupport
/-! # A future-continuous ambient endpoint with nonempty common support -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- The actual restricted-reference endpoint construction can be chosen time continuous
at the new least time, with nonempty intrinsic support. All old future slice isometries,
exact kernel transport and all original-terminal primal W1 realizations are retained.
This still keeps the whole ambient slice and does not claim full intrinsic support. -/
theorem ConjugateHeatFlow.exists_future_continuous_endpoint_flow_of_restrict
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    {J : Set ℝ} (hJI : J ⊆ I) (ν : (F.restrict hJI).ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (ν.probability t : Measure ((F.restrict hJI).Slice t))
      (ν.probability t) ≠ ∞)
    {s : ℕ → I} (hsJ : ∀ n, (s n : ℝ) ∈ J) (hs : Antitone s) {a : ℝ} (haI : a ∉ I)
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)), G.IsHConcentrated H ∧
        G.IsTimeContinuousAt ⟨a, Or.inl rfl⟩ ∧
        (G.sliceSupport ⟨a, Or.inl rfl⟩).Nonempty ∧
        ∃ e : ∀ T : {t : I // a < (t : ℝ)},
          F.Slice T.1 ≃ᵢ G.Slice ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩,
          (∀ S T (hST : S.1 ≤ T.1) x,
            (F.kernel S.1 T.1 hST x).map (e S) =
              G.kernel ⟨S.1, Or.inr ⟨S.1.property, S.property⟩⟩
                ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ hST (e T x)) ∧
          ∃ i : ∀ n, F.Slice (s (φ n)) → G.Slice ⟨a, Or.inl rfl⟩,
            (∀ n, Isometry (i n)) ∧
            ∀ T : {t : I // a < (t : ℝ)},
              ∃ (N : ℕ) (hN : ∀ n, N ≤ n → s (φ n) ≤ T.1), ∀ x,
                Tendsto (fun n => wassersteinOnePrimal
                  ((F.kernelProbability (s (φ (n + N))) T.1
                    (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
                  (G.kernelProbability ⟨a, Or.inl rfl⟩
                    ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property.le (e T x)))
                  atTop (𝓝 0) := by
  obtain ⟨φ, hφ, G, hG, e, he, i, hi, hlim⟩ :=
    ν.exists_future_endpoint_flow_of_restrict F hF hJI hfin hsJ hs haI ht
  have has (n : ℕ) : a < (s n : ℝ) := by
    have hn := (show Antitone (fun n => (s n : ℝ)) from hs).le_of_tendsto ht n
    exact lt_of_le_of_ne hn (fun he => haI (he ▸ (s n).property))
  let T : {t : I // a < (t : ℝ)} := ⟨s 0, has 0⟩
  obtain ⟨x⟩ := (ν.probability ⟨s 0, hsJ 0⟩).nonempty
  have hc : G.IsTimeContinuousAt ⟨a, Or.inl rfl⟩ := by
    apply isTimeContinuousAt_of_endpoint_kernel_realization F a G hG e he
      (fun n => s (φ n)) (fun n => has (φ n)) (ht.comp hφ.tendsto_atTop) i hi T x
    obtain ⟨N, hN, hl⟩ := hlim T
    exact ⟨N, hN, hl x⟩
  have hne : (G.sliceSupport ⟨a, Or.inl rfl⟩).Nonempty := by
    rw [G.sliceSupport_eq_kernel_support ⟨a, Or.inl rfl⟩
      ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property (e T x)]
    exact Measure.nonempty_support (MeasureTheory.IsProbabilityMeasure.ne_zero _)
  exact ⟨φ, hφ, G, hG, hc, hne, e, he, i, hi, hlim⟩
end Bamler.MetricFlow
