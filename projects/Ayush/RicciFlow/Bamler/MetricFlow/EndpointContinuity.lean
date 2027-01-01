/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureTimeContinuitySequences
import RicciFlow.MeasureTheory.GromovWassersteinOne.Separation
/-! # Future continuity from one realized point-kernel sequence -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
/-- At a least time, convergence of one fixed future point's backward kernels in GW1
along one strictly future approaching sequence implies universal time continuity.
No support hypothesis or monotonicity of the sequence is required. -/
theorem isTimeContinuousAt_of_kernel_gromov_sequence_of_least
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (a : I) (ha : ∀ t : I, a ≤ t) (T : I) (hT : a < T) (x : F.Slice T)
    (s : ℕ → I) (has : ∀ n, a < s n) (hsT : ∀ n, s n ≤ T)
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 (a : ℝ)))
    (hlim : Tendsto (fun n => gromovWassersteinOne
      (F.kernelProbability (s n) T (hsT n) x)
      (F.kernelProbability a T hT.le x)) atTop (𝓝 0)) :
    F.IsTimeContinuousAt a := by
  let J := I ∩ Iic (T : ℝ)
  have hJI : J ⊆ I := inter_subset_left
  have haJ : (a : ℝ) ∈ J := ⟨a.property, hT.le⟩
  let ν := F.conjugateHeatKernel T x
  have hfin := F.conjugateHeatKernel_variance_ne_top hF T x
  refine F.isTimeContinuousAt_of_local_conjugateHeatFlow_of_least
    hF a ha hJI haJ (show 0 < (T : ℝ) - a by exact sub_pos.mpr hT) ?_ ν hfin ?_
  · intro t h
    exact ⟨h.1, by change t ≤ (T : ℝ); have := h.2.2; linarith⟩
  · apply (ν.continuousAt_mean_iff_sequences_gromovWassersteinOne
      (F.restrict hJI) (hF.restrict F hJI) ⟨a, haJ⟩ hfin).mpr
    constructor
    · exact Or.inl (comap_nhdsLT_eq_bot_of_forall_ge ⟨a, haJ⟩
        (fun t => ha ⟨t, hJI t.property⟩))
    · exact Or.inr ⟨(fun n => ⟨s n, (s n).property, hsT n⟩),
        has, ht, hlim⟩
end Bamler.MetricFlow
namespace Bamler.MetricFlow
/-- An ambient endpoint flow preserving the old future kernels is time continuous at
its least time if one future point's kernels converge there along isometrically
embedded old slices. The realization may be supplied only on an admissible tail. -/
theorem isTimeContinuousAt_of_endpoint_kernel_realization
    {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ)
    (G : MetricFlow.{u} ({a} ∪ (I ∩ Ioi a))) {H : ℝ≥0} (hG : G.IsHConcentrated H)
    (e : ∀ T : {t : I // a < (t : ℝ)},
      F.Slice T.1 ≃ᵢ G.Slice ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩)
    (he : ∀ S T (hST : S.1 ≤ T.1) x,
      (F.kernel S.1 T.1 hST x).map (e S) =
        G.kernel ⟨S.1, Or.inr ⟨S.1.property, S.property⟩⟩
          ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ hST (e T x))
    (s : ℕ → I) (has : ∀ n, a < (s n : ℝ))
    (ht : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 a))
    (i : ∀ n, F.Slice (s n) → G.Slice ⟨a, Or.inl rfl⟩) (hi : ∀ n, Isometry (i n))
    (T : {t : I // a < (t : ℝ)}) (x : F.Slice T.1)
    (hlim : ∃ (N : ℕ) (hN : ∀ n, N ≤ n → s n ≤ T.1),
      Tendsto (fun n => wassersteinOnePrimal
        ((F.kernelProbability (s (n + N)) T.1
          (hN (n + N) (Nat.le_add_left N n)) x).map (i (n + N)))
        (G.kernelProbability ⟨a, Or.inl rfl⟩
          ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩ T.property.le (e T x)))
        atTop (𝓝 0)) :
    G.IsTimeContinuousAt ⟨a, Or.inl rfl⟩ := by
  obtain ⟨N, hN, hlim⟩ := hlim
  let s' (n : ℕ) : {t : I // a < (t : ℝ)} := ⟨s (n + N), has (n + N)⟩
  let u (n : ℕ) : ({a} ∪ (I ∩ Ioi a) : Set ℝ) :=
    ⟨s (n + N), Or.inr ⟨(s (n + N)).property, has (n + N)⟩⟩
  let T' : ({a} ∪ (I ∩ Ioi a) : Set ℝ) :=
    ⟨T.1, Or.inr ⟨T.1.property, T.property⟩⟩
  have huT (n : ℕ) : u n ≤ T' := hN (n + N) (Nat.le_add_left N n)
  refine G.isTimeContinuousAt_of_kernel_gromov_sequence_of_least hG
    ⟨a, Or.inl rfl⟩ ?_ T' T.property (e T x) u
    (fun n => has (n + N)) huT (ht.comp (tendsto_add_atTop_nat N)) ?_
  · intro t
    rcases t.property with ht | ht
    · exact (show a ≤ (t : ℝ) from le_of_eq ht.symm)
    · exact ht.2.le
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le)
    intro n
    let μ := F.kernelProbability (s (n + N)) T.1 (huT n) x
    let μ' := G.kernelProbability (u n) T' (huT n) (e T x)
    let ν := G.kernelProbability ⟨a, Or.inl rfl⟩ T' T.property.le (e T x)
    have hm : μ.map (e (s' n)) = μ' := by
      apply ProbabilityMeasure.toMeasure_injective
      simpa only [μ, μ', kernelProbability, ProbabilityMeasure.toMeasure_map,
        Measure.coe_toProbabilityMeasure] using he (s' n) T (huT n) x
    have hz := gromovWassersteinOne_eq_zero_of_isometry_map_eq μ μ'
      (e (s' n)).isometry hm
    calc
      gromovWassersteinOne μ' ν ≤
          gromovWassersteinOne μ' μ + gromovWassersteinOne μ ν :=
        gromovWassersteinOne_triangle μ' μ ν
      _ = gromovWassersteinOne μ ν := by
        rw [gromovWassersteinOne_comm μ' μ, hz, zero_add]
      _ ≤ wassersteinOnePrimal (μ.map (i (n + N))) ν := by
        rw [gromovWassersteinOne_comm μ ν, wassersteinOnePrimal_comm]
        exact gromovWassersteinOne_le_wassersteinOnePrimal_map ν μ (hi (n + N))
end Bamler.MetricFlow
