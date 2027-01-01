/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.AdjoinIntermediateFromEndpoint
import RicciFlow.Bamler.MetricFlow.PastKernelRealization
import RicciFlow.Bamler.MetricFlow.EndpointSupportedKernels
import RicciFlow.Bamler.MetricFlow.EndpointContinuity
/-! # A supported continuous new time in the full old domain -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- A realized continuous ambient endpoint with an actual old future point gives a
full old-domain extension. Incoming support kernels and simultaneous outgoing
kernels are constructed. Every kernel map is retained, H is unchanged, and the
new slice has full intrinsic support and universal future continuity. -/
theorem exists_adjoin_intermediate_of_realized_endpoint
    {I : Set ℝ} (F : MetricFlow.{u} I) {a : ℝ}
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (haI : a ∉ I)
    (G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a))) (hG : G.IsHConcentrated H)
    (hc : G.IsFutureContinuousAt ⟨a, Or.inl rfl⟩)
    (e : ∀ U : {t : I // a < (t : ℝ)},
      F.Slice U.1 ≃ᵢ G.Slice ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩)
    (he : ∀ U V (hUV : U.1 ≤ V.1) z,
      (F.kernel U.1 V.1 hUV z).map (e U) =
        G.kernel ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩
          ⟨V.1, Or.inr ⟨V.1.property, V.property⟩⟩ hUV (e V z))
    (r : ℕ → I) (har : ∀ n, a < (r n : ℝ))
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 a))
    (i : ∀ n, F.Slice (r n) → G.Slice ⟨a, Or.inl rfl⟩)
    (hi : ∀ n, Isometry (i n))
    (hlim : ∀ T : {t : I // a < (t : ℝ)},
      ∃ (N : ℕ) (hN : ∀ n, N ≤ n → r n ≤ T.1), ∀ x,
        Tendsto (fun n => wassersteinOnePrimal
          ((F.kernelProbability (r (n + N)) T.1
            (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
          (G.kernelProbability ⟨a, Or.inl rfl⟩
            ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property.le (e T x)))
          atTop (𝓝 0))
    (T : {t : I // a < (t : ℝ)}) (w : F.Slice T.1) :
    ∃ K : PastKernelLimit F a (G.sliceSupport ⟨a, Or.inl rfl⟩),
      ∃ β : ∀ U : {t : I // a < (t : ℝ)},
          Kernel (F.Slice U.1) (G.sliceSupport ⟨a, Or.inl rfl⟩),
        (∀ U, IsMarkovKernel (β U)) ∧
        (∀ U z, (β U z).map Subtype.val = G.kernel ⟨a, Or.inl rfl⟩
          ⟨U.1, Or.inr ⟨U.1.property, U.property⟩⟩ U.property.le (e U z)) ∧
    ∃ P : MetricFlow.{u} ({a} ∪ I), P.IsHConcentrated H ∧
      P.sliceSupport ⟨a, Or.inl rfl⟩ = univ ∧
      P.IsFutureContinuousAt ⟨a, Or.inl rfl⟩ ∧
      ∃ i₀ : (G.sliceSupport ⟨a, Or.inl rfl⟩) ≃ᵢ P.Slice ⟨a, Or.inl rfl⟩,
        ∃ e₀ : ∀ T : I, F.Slice T ≃ᵢ P.Slice ⟨T, Or.inr T.property⟩,
          (∀ S T (hST : S ≤ T) x,
            (F.kernel S T hST x).map (e₀ S) =
              P.kernel ⟨S, Or.inr S.property⟩ ⟨T, Or.inr T.property⟩ hST (e₀ T x)) ∧
          (∀ U x, (β U x).map i₀ =
            P.kernel ⟨a, Or.inl rfl⟩ ⟨U.1, Or.inr U.1.property⟩ U.property.le (e₀ U.1 x)) ∧
          (∀ S x, (K.kernel S x).map (e₀ S.1) =
            P.kernel ⟨S.1, Or.inr S.1.property⟩ ⟨a, Or.inl rfl⟩ S.property.le (i₀ x)) := by
  have : CompleteSpace (G.sliceSupport ⟨a, Or.inl rfl⟩) :=
    (G.isClosed_sliceSupport _).completeSpace_coe
  obtain ⟨K, hcross⟩ :=
    F.exists_pastKernelLimit_of_endpoint_realization a G hG hc r har hr e i hi hlim T w
  obtain ⟨β, hβ, hmap, hpos⟩ := F.exists_endpoint_support_lifts a G e
  have : ∀ U, IsMarkovKernel (β U) := hβ
  obtain ⟨P, hP, j₀, j, hold, hin, hout⟩ :=
    K.exists_adjoin_intermediate_of_endpoint_lifts hF haI G hG Subtype.val
      isometry_subtype_coe e he β hmap r har hr hcross
  have hcP : P.IsFutureContinuousAt ⟨a, Or.inl rfl⟩ := by
    let J := ({a} ∪ I) ∩ Ici a
    let Q := P.restrict (show J ⊆ {a} ∪ I from inter_subset_left)
    let a' : J := ⟨a, Or.inl rfl, (show a ≤ a from le_rfl)⟩
    let T' : J := ⟨T.1, Or.inr T.1.property, T.property.le⟩
    obtain ⟨N, hN, hlimT⟩ := hlim T
    let s (n : ℕ) : J := ⟨r (n + N), Or.inr (r (n + N)).property, (har (n + N)).le⟩
    have hsT (n : ℕ) : s n ≤ T' := hN (n + N) (Nat.le_add_left N n)
    change Q.IsTimeContinuousAt a'
    apply Q.isTimeContinuousAt_of_kernel_gromov_sequence_of_least
      (hP.restrict P inter_subset_left) a' (fun t => t.property.2) T' T.property
      (j T.1 w) s (fun n => har (n + N)) hsT (hr.comp (tendsto_add_atTop_nat N))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlimT w)
      (fun _ => bot_le)
    intro n
    let μ := F.kernelProbability (r (n + N)) T.1 (hsT n) w
    let μP := Q.kernelProbability (s n) T' (hsT n) (j T.1 w)
    let ν := (β T w).toProbabilityMeasure
    let νP := Q.kernelProbability a' T' T.property.le (j T.1 w)
    have hm : μ.map (j (r (n + N))) = μP := by
      apply ProbabilityMeasure.toMeasure_injective
      change (F.kernel (r (n + N)) T.1 (hsT n) w).map (j (r (n + N))) =
        P.kernel ⟨r (n + N), Or.inr (r (n + N)).property⟩
          ⟨T.1, Or.inr T.1.property⟩ (hsT n) (j T.1 w)
      exact hold (r (n + N)) T.1 (hsT n) w
    have hn : ν.map j₀ = νP := by
      apply ProbabilityMeasure.toMeasure_injective
      change (β T w).map j₀ = P.kernel ⟨a, Or.inl rfl⟩
        ⟨T.1, Or.inr T.1.property⟩ T.property.le (j T.1 w)
      exact hin T w
    have hg : ν.map Subtype.val = G.kernelProbability ⟨a, Or.inl rfl⟩
        ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property.le (e T w) := by
      apply ProbabilityMeasure.toMeasure_injective
      simpa only [ν, kernelProbability, ProbabilityMeasure.toMeasure_map,
        Measure.coe_toProbabilityMeasure] using hmap T w
    have hm0 := gromovWassersteinOne_eq_zero_of_isometry_map_eq μ μP
      (j (r (n + N))).isometry hm
    have hn0 := gromovWassersteinOne_eq_zero_of_isometry_map_eq ν νP j₀.isometry hn
    change gromovWassersteinOne μP νP ≤ _
    calc
      gromovWassersteinOne μP νP ≤ gromovWassersteinOne μP μ +
          (gromovWassersteinOne μ ν + gromovWassersteinOne ν νP) :=
        (gromovWassersteinOne_triangle μP μ νP).trans
          (add_le_add_right (gromovWassersteinOne_triangle μ ν νP) _)
      _ = gromovWassersteinOne μ ν := by
        rw [gromovWassersteinOne_comm μP μ, hm0, hn0, zero_add, add_zero]
      _ ≤ wassersteinOnePrimal (μ.map (i (n + N))) (ν.map Subtype.val) := by
        let E : Metric.CommonEmbedding (F.Slice (r (n + N)))
            (G.sliceSupport ⟨a, Or.inl rfl⟩) :=
          ⟨G.Slice ⟨a, Or.inl rfl⟩, inferInstance, inferInstance, inferInstance,
            inferInstance, inferInstance, i (n + N), Subtype.val,
            hi (n + N), isometry_subtype_coe⟩
        exact gromovWassersteinOne_le_cost μ ν E
      _ = _ := by rw [hg]
  refine ⟨K, β, hβ, hmap, P, hP, ?_, hcP, j₀, j, hold, hin, hout⟩
  rw [P.sliceSupport_eq_kernel_support ⟨a, Or.inl rfl⟩
    ⟨T.1, Or.inr T.1.property⟩ T.property (j T.1 w), ← hin T w]
  have : (β T w).IsOpenPosMeasure := hpos T w
  have : ((β T w).map j₀).IsOpenPosMeasure :=
    j₀.continuous.isOpenPosMeasure_map j₀.surjective
  exact Measure.support_eq_univ
end Bamler.MetricFlow
