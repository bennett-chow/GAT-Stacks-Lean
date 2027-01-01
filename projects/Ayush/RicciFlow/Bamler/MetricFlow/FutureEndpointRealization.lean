/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.AllFutureKernelGaussian
import RicciFlow.Bamler.MetricFlow.AdjoinPastEndpoint
/-! # An actual metric flow realizing the future kernel limits at one new time -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- A finite-variance reference conjugate flow on a subdomain and a decreasing sequence
approaching a missing time produce an actual H-concentrated metric flow on the new time
and all original strictly future times. The original future kernels are preserved, and
one subsequence of isometric source embeddings realizes all new endpoint kernels in
primal W1. Full Gaussian regularization is included in the produced metric flow. -/
theorem ConjugateHeatFlow.exists_future_endpoint_flow_of_restrict
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    {J : Set ℝ} (hJI : J ⊆ I) (ν : (F.restrict hJI).ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (ν.probability t : Measure ((F.restrict hJI).Slice t))
      (ν.probability t) ≠ ∞)
    {s : ℕ → I} (hsJ : ∀ n, (s n : ℝ) ∈ J) (hs : Antitone s) {a : ℝ} (haI : a ∉ I)
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)), G.IsHConcentrated H ∧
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
  obtain ⟨φ, hφ, Z, mZ, cZ, sZ, bZ, BZ, i, hi, K, hK, hrows, hcomp, hgauss⟩ :=
    ν.exists_all_future_kernel_limits_gaussian_of_restrict F hF hJI hfin hsJ hs haI ht
  obtain ⟨G, hG, i₀, e, hKmap, he⟩ :=
    F.exists_adjoin_past_endpoint hF a K hcomp (fun T => (hrows T).2.1) hgauss
  refine ⟨φ, hφ, G, hG, e, he, (fun n => i₀ ∘ i n),
    (fun n => i₀.isometry.comp (hi n)), ?_⟩
  intro T
  obtain ⟨N, hN, hlim⟩ := (hrows T).2.2
  refine ⟨N, hN, fun x => ?_⟩
  have hrow : ((K T) x).toProbabilityMeasure.map i₀ =
      G.kernelProbability ⟨a, Or.inl rfl⟩
        ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property.le (e T x) := by
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [ProbabilityMeasure.toMeasure_map, kernelProbability,
      Measure.coe_toProbabilityMeasure] using hKmap T x
  apply (hlim x).congr
  intro n
  rw [← hrow, ← ProbabilityMeasure.map_map _ i₀.continuous.measurable
    (hi (n + N)).continuous.measurable]
  exact (wassersteinOnePrimal_map_eq _ _ i₀.isometry).symm
end Bamler.MetricFlow
