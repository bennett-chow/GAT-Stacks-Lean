/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FlatEntropyObservation

/-! # One limiting Nash entropy before the second blowdown scales are selected -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace BryantBlueprint
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact

/-- The source entropy is antitone in every positive first-scale waiting time,
including scales below one. Clipping at the first face preserves that monotonicity. -/
theorem ClosedFlowSource.scaleEntropy_antitoneOn_pos (S : ClosedFlowSource.{u})
    (b : Ico 0 S.endTime) (p : S.flow.Slice b) (l : ℝ≥0) [NeZero l] (hb : 0 < (b : ℝ))
    {K : KernelFunction S.Space}
    (hK : IsEvolvingHeatKernel S.solution.family.metric (S.halfTime b) b K) :
    AntitoneOn (S.scaleEntropy b p K l) (Ioi 0) := by
  let : MeasurableSpace S.Space := borel S.Space
  let : BorelSpace S.Space := ⟨rfl⟩
  have ha : 0 < (S.halfTime b : ℝ) := half_pos hb
  have hab : S.halfTime b < b := half_lt_self hb
  have hmem (r : ℝ) (hr : 0 < r) : physicalProfileLag b l r ∈ Ioc 0 ((b : ℝ) - S.halfTime b) := by
    refine ⟨lt_min (half_pos hb) (div_pos hr MetricFlow.sq_scale_pos), ?_⟩
    have hh := min_le_left ((b : ℝ)/2) (r / (l : ℝ)^2)
    change min _ _ ≤ (b : ℝ) - (b : ℝ)/2
    linarith
  intro r hr r' hr' hrr
  exact pointedNashEntropy_antitoneOn_scale S.solution S.solves hK
    (S.metricFamilyLocallySmoothOn ha hab.le b.2.2) le_rfl
    (fun _ h => ⟨ha.trans h.1,h.2.trans b.2.2⟩)
    (fun _ h => ⟨ha.le.trans h.1,h.2.trans_lt b.2.2⟩) (by simp [Euc])
    ((S.coords b).symm p) (hmem r hr) (hmem r' hr')
    (min_le_min_left _ (div_le_div_of_nonneg_right hrr (sq_nonneg _)))

/-- The same first-source subsequence, physical kernels, and entropy work for every
second blowdown scale sequence. The source index may depend on the scale index. -/
theorem ClosedFlowSource.exists_common_flat_entropy_windows_and_floor (S : ClosedFlowSource.{u})
    (b : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (b n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hb : ∀ n, 0 < (b n : ℝ))
    (hdepth : Tendsto (fun n => (l n : ℝ) ^ 2 * ((b n : ℝ) / 2)) atTop atTop) :
    ∃ (K : ℕ → KernelFunction S.Space) (σ : ℕ → ℕ) (L : ℝ), StrictMono σ ∧
      (∀ n, IsEvolvingHeatKernel S.solution.family.metric (S.halfTime (b n)) (b n) (K n)) ∧
      (∀ r > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
        L - ε < S.scaleEntropy (b (σ i)) (p (σ i)) (K (σ i)) (l (σ i)) r) ∧
      ∀ (d : ℕ → ℝ≥0) [∀ n, NeZero (d n)], Tendsto (fun k => (d k : ℝ)) atTop (𝓝 0) →
      ∀ m, ∀ᶠ k in atTop, ∀ᶠ i in atTop,
        S.HasFlatNashWindow (b (σ i)) (p (σ i)) (K (σ i)) (((d k : ℝ) * (l (σ i) : ℝ))^2)
          (sq_pos_of_pos (mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne (d k))))
            (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne (l (σ i))))))) m L := by
  obtain ⟨Y,K,hK,hbnd,hm⟩ := S.exists_scale_entropy_rows b p l hb
  obtain ⟨σ,L,hσ,_,hflat⟩ := exists_scale_profile_subsequence hbnd hm
  refine ⟨K,σ,L,hσ,hK,?_,?_⟩
  · intro r hr ε hε
    obtain ⟨m,h⟩ := hflat ε hε
    let v := max r ((m : ℝ) + 1)
    have hv : (m : ℝ) + 1 ≤ v := le_max_right _ _
    filter_upwards [h v] with i hi
    have hlow := (abs_lt.mp (hi v ⟨hv,le_rfl⟩)).1
    have hrv : r ≤ v := le_max_left _ _
    have hanti := S.scaleEntropy_antitoneOn_pos (b (σ i)) (p (σ i)) (l (σ i)) (hb _) (hK _)
    have hmon := @hanti r hr v (hr.trans_le hrv) hrv
    linarith only [hlow,hmon]
  intro d hne hd m
  let A := (m : ℝ)+1
  have hA : 0 < A := by positivity
  obtain ⟨m₀,h₀⟩ := hflat A⁻¹ (inv_pos.mpr hA)
  have hd₀ : Tendsto (fun k => ((m₀ : ℝ)+1) * (d k : ℝ)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := (m₀ : ℝ)+1)).mul (hd.pow 2)
  filter_upwards [hd₀.eventually_lt_const (inv_pos.mpr hA)] with k hk
  have hdpos : 0 < (d k : ℝ)^2 := MetricFlow.sq_scale_pos
  filter_upwards [h₀ (A/(d k : ℝ)^2),
    (hdepth.comp hσ.tendsto_atTop).eventually_ge_atTop (A/(d k : ℝ)^2)] with i hi hiD
  let n := σ i
  let c := ((d k : ℝ) * (l n : ℝ))^2
  have hlpos : 0 < (l n : ℝ)^2 := MetricFlow.sq_scale_pos
  have hc : 0 < c := by simpa only [c,mul_pow] using mul_pos hdpos hlpos
  have heq (τ : ℝ) : (τ/(d k : ℝ)^2)/(l n : ℝ)^2 = τ/c := by dsimp only [c]; ring
  have hbwd : A/c ≤ (b n : ℝ)/2 := by
    rw [← heq, div_le_iff₀ hlpos, mul_comm]
    exact hiD
  refine ⟨hbwd, ?_⟩
  intro τ hτ
  have hτpos : 0 < τ := (inv_pos.mpr hA).trans_le hτ.1
  have hτr : τ/(d k : ℝ)^2 ∈ Icc ((m₀ : ℝ)+1) (A/(d k : ℝ)^2) :=
    ⟨(le_div_iff₀ hdpos).mpr (hk.le.trans hτ.1),div_le_div_of_nonneg_right hτ.2 hdpos.le⟩
  have hprofile := hi _ hτr
  have hτb : τ/c ≤ (b n : ℝ)/2 := (div_le_div_of_nonneg_right hτ.2 hc.le).trans hbwd
  change |pointedNashEntropy S.solution.family.metric (K n)
    ((b n : ℝ) - min ((b n : ℝ)/2) ((τ/(d k : ℝ)^2)/(l n : ℝ)^2))
    (b n) ((S.coords (b n)).symm (p n)) - L| < A⁻¹ at hprofile
  rw [heq, min_eq_right hτb] at hprofile
  have hs : (S.halfTime (b n) : ℝ) ≤ (b n : ℝ) - τ/c := by
    change (b n : ℝ)/2 ≤ _
    linarith
  have hN := pointedNashEntropy_parabolic_rescale (hK n) hs
    (sub_lt_self _ (div_pos hτpos hc)) le_rfl c hc (b n) ((S.coords (b n)).symm (p n))
  have htime : c * (((b n : ℝ) - τ/c) - b n) = -τ := by field_simp; ring
  simp only [htime, sub_self, mul_zero] at hN
  rwa [hN]

/-- Simultaneous flat windows on all second-scale sequences. -/
theorem ClosedFlowSource.exists_common_flat_entropy_windows (S : ClosedFlowSource.{u})
    (b : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (b n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hb : ∀ n, 0 < (b n : ℝ))
    (hdepth : Tendsto (fun n => (l n : ℝ) ^ 2 * ((b n : ℝ) / 2)) atTop atTop) :
    ∃ (K : ℕ → KernelFunction S.Space) (σ : ℕ → ℕ) (L : ℝ), StrictMono σ ∧
      (∀ n, IsEvolvingHeatKernel S.solution.family.metric (S.halfTime (b n)) (b n) (K n)) ∧
      ∀ (d : ℕ → ℝ≥0) [∀ n, NeZero (d n)], Tendsto (fun k => (d k : ℝ)) atTop (𝓝 0) →
      ∀ m, ∀ᶠ k in atTop, ∀ᶠ i in atTop,
        S.HasFlatNashWindow (b (σ i)) (p (σ i)) (K (σ i)) (((d k : ℝ) * (l (σ i) : ℝ))^2)
          (sq_pos_of_pos (mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne (d k))))
            (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne (l (σ i))))))) m L := by
  obtain ⟨K,σ,L,hσ,hK,_,h⟩ := S.exists_common_flat_entropy_windows_and_floor b p l hb hdepth
  exact ⟨K,σ,L,hσ,hK,h⟩

end BryantBlueprint
