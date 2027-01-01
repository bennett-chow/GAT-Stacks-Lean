/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointSourceEndpoint
import RicciFlow.Bamler.MetricFlow.EmptyFutureEndpoint
/-! # A continuous ambient endpoint at any missing right-limit time -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- Every missing right-limit time of an H-concentrated metric flow has an actual
H-concentrated, time-continuous ambient endpoint extension retaining all old strictly
future slices and kernels. A strict approaching sequence and simultaneous primal-W1
kernel realizations are produced. Empty future slices are allowed. Full support in
the nonempty case and preservation of earlier old times are not asserted. -/
theorem exists_future_continuous_endpoint
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    {a : ℝ} (ha : a ∈ rightLimitClosure I) (haI : a ∉ I) :
    ∃ r : ℕ → I, StrictAnti r ∧ (∀ n, a < (r n : ℝ)) ∧
      Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a) ∧
      ∃ G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a)), G.IsHConcentrated H ∧
        G.IsTimeContinuousAt ⟨a, Or.inl rfl⟩ ∧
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
  classical
  by_cases hpoint : ∃ T : I, a < (T : ℝ) ∧ Nonempty (F.Slice T)
  · obtain ⟨T, hT, ⟨x⟩⟩ := hpoint
    obtain ⟨r, hr, har, ht, G, hG, hc, _, e, he, i, hi, hlim⟩ :=
      F.exists_future_continuous_endpoint_of_future_point hF ha haI T hT x
    exact ⟨r, hr, har, ht, G, hG, hc, e, he, i, hi, hlim⟩
  · have hEmpty (U : {t : I // a < (t : ℝ)}) : IsEmpty (F.Slice U.1) :=
      ⟨fun x => hpoint ⟨U.1, U.property, ⟨x⟩⟩⟩
    obtain ⟨u, hu, hua, hau, hut⟩ := exists_strictAnti_seq_of_mem_rightLimitClosure ha haI
    let r (n : ℕ) : I := ⟨u n, hu n⟩
    obtain ⟨G, hG, hc, hE, _, e, he⟩ :=
      F.exists_empty_future_endpoint hF a (r 0) (hau 0) hEmpty
    let i (n : ℕ) : F.Slice (r n) → G.Slice ⟨a, Or.inl rfl⟩ :=
      fun x => False.elim ((hEmpty ⟨r n, hau n⟩).false x)
    have hi (n : ℕ) : Isometry (i n) :=
      fun x => False.elim ((hEmpty ⟨r n, hau n⟩).false x)
    refine ⟨r, hua, hau, hut, G, hG, hc, e, he, i, hi, ?_⟩
    intro T
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hut).2 (T.1 : ℝ) T.property)
    refine ⟨N, (fun n hn => (hN n hn).le), ?_⟩
    intro x
    exact False.elim ((hEmpty T).false x)
end Bamler.MetricFlow
