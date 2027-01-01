/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureContinuousEndpoint
import RicciFlow.Topology.Order.RightLimitClosure
/-! # Constructing the endpoint reference from one future point -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- At a missing right-limit time, one actual strictly future point supplies the
finite-variance reference flow needed to construct a continuous ambient endpoint.
A strictly decreasing old-time sequence, all old-future slice isometries and all
endpoint kernel realizations are produced; no reference flow is assumed. -/
theorem exists_future_continuous_endpoint_of_future_point
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    {a : ℝ} (ha : a ∈ rightLimitClosure I) (haI : a ∉ I)
    (T : I) (haT : a < (T : ℝ)) (x : F.Slice T) :
    ∃ r : ℕ → I, StrictAnti r ∧ (∀ n, a < (r n : ℝ)) ∧
      Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a) ∧
      ∃ G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)), G.IsHConcentrated H ∧
        G.IsTimeContinuousAt ⟨a, Or.inl rfl⟩ ∧
        (G.sliceSupport ⟨a, Or.inl rfl⟩).Nonempty ∧
        ∃ e : ∀ T : {t : I // a < (t : ℝ)},
          F.Slice T.1 ≃ᵢ G.Slice ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩,
          (∀ S T (hST : S.1 ≤ T.1) x,
            (F.kernel S.1 T.1 hST x).map (e S) =
              G.kernel ⟨S.1, Or.inr ⟨S.1.property, S.property⟩⟩
                ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ hST (e T x)) ∧
          ∃ i : ∀ n, F.Slice (r n) → G.Slice ⟨a, Or.inl rfl⟩,
            (∀ n, Isometry (i n)) ∧
            ∀ T : {t : I // a < (t : ℝ)},
              ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T.1), ∀ x,
                Tendsto (fun n => wassersteinOnePrimal
                  ((F.kernelProbability (r (n + N)) T.1
                    (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
                  (G.kernelProbability ⟨a, Or.inl rfl⟩
                    ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property.le (e T x)))
                  atTop (𝓝 0) := by
  obtain ⟨u, hu, hua, hau, hut⟩ := exists_strictAnti_seq_of_mem_rightLimitClosure ha haI
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hut).2 (T : ℝ) haT)
  let s (n : ℕ) : I := ⟨u (n + N), hu (n + N)⟩
  have hs : Antitone s := fun m n h => hua.antitone (Nat.add_le_add_right h N)
  have hsJ (n : ℕ) : (s n : ℝ) ∈ I ∩ Iic (T : ℝ) :=
    ⟨(s n).property, (hN (n + N) (Nat.le_add_left N n)).le⟩
  have ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a) :=
    hut.comp (tendsto_add_atTop_nat N)
  let ν := F.conjugateHeatKernel T x
  obtain ⟨φ, hφ, G, hG, hc, hne, e, he, i, hi, hlim⟩ :=
    ν.exists_future_continuous_endpoint_flow_of_restrict F hF inter_subset_left
      (F.conjugateHeatKernel_variance_ne_top hF T x) hsJ hs haI ht
  refine ⟨(fun n => s (φ n)), ?_, (fun n => hau (φ n + N)),
    ht.comp hφ.tendsto_atTop, G, hG, hc, hne, e, he, i, hi, hlim⟩
  intro m n hmn
  exact hua (Nat.add_lt_add_right (hφ hmn) N)
end Bamler.MetricFlow
