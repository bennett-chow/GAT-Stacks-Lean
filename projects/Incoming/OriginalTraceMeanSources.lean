/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceMean
import OriginalAffineHessianSources
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Oscillation from two local lower traces -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Local neighborhoods and constants precede the family members.
The first trace is for the negative of the normalized deficit.
The second is for its bounded exponential relative to the maximum. -/
def nativeTraceOscillationContract : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
    (ρ : Measure E) [Measure.IsAddHaarMeasure ρ] (P : ℝ), 0 < P →
    ∀ R : (M → ℝ) → ℝ → Prop,
    (∀ x : M, ∃ U : Set E, ∃ L : ℝ, U ∈ 𝓝 (chartAt E x x) ∧ 0 ≤ L ∧
      ∀ (v : M → ℝ) (W : ℝ), R v W → Continuous v → (∀ y, 0 ≤ v y ∧ v y ≤ W) →
      ∀ p ∈ U ∩ (chartAt E x).target,
        let u := fun z => v ((chartAt E x).symm z)
        nativeLowerLineTrace (fun z => -u z) p L ∧
          nativeLowerLineTrace (fun z => Real.exp (-P * (W - u z))) p L) →
    ∃ C : ℝ, ∀ (v : M → ℝ) (W : ℝ), R v W → Continuous v → (∀ y, 0 ≤ v y ∧ v y ≤ W) →
      (∃ x, v x = 0) → (∃ y, v y = W) → W ≤ C

open Metric

/-- Instantiate the correction with the actual strict mean. -/
theorem native_trace_mean : nativeTraceMeanContract :=
  native_trace_mean_of_strict native_strict_ball

private theorem trace_core {E : Type*} [MetricSpace E] {U : Set E} {x : E}
    (hu : U ∈ 𝓝 x) (L : ℝ) :
    ∃ r : ℝ, 0 < r ∧ closedBall x (4 * r) ⊆ U ∧
      (L + 1) * (3 * r) ^ 2 ≤ 1 ∧ (L + 1) * r ^ 2 ≤ 1 / 2 := by
  obtain ⟨s, hs, h⟩ := Metric.mem_nhds_iff.mp hu
  have ht : ∀ᶠ r : ℝ in 𝓝[>] 0,
      4 * r < s ∧ (L + 1) * (3 * r) ^ 2 < 1 ∧ (L + 1) * r ^ 2 < 1 / 2 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    apply Eventually.and
    · exact (show Continuous (fun r : ℝ => 4 * r) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using hs))
    apply Eventually.and
    · exact (show Continuous (fun r : ℝ => (L + 1) * (3 * r) ^ 2) by
        fun_prop).continuousAt.eventually (gt_mem_nhds (by norm_num))
    exact (show Continuous (fun r : ℝ => (L + 1) * r ^ 2) by
      fun_prop).continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨r, hr, h₀, h₁, h₂⟩ :=
    ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and ht).exists
  exact ⟨r, hr, (closedBall_subset_ball h₀).trans h, h₁.le, h₂.le⟩

/-- The choice of radius depends only on the local lower bound
and the chart, before choosing any potential or extremizer. -/
theorem native_trace_oscillation : nativeTraceOscillationContract := by
  intro E M _ _ _ _ _ _ _ _ _ _ _ ρ _ P hp R hall
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  apply native_fixed_local_mean ρ P hp R
  intro x
  let c := chartAt E x
  obtain ⟨U, L, hu, hL, h⟩ := hall x
  have hx : c.target ∈ 𝓝 (c x) :=
    c.open_target.mem_nhds (c.map_source (mem_chart_source E x))
  obtain ⟨r, hr, ht, h₁, h₂⟩ := trace_core (inter_mem hu hx) L
  refine ⟨r, hr, fun _ hp => (ht hp).2, ?_⟩
  intro v W hR hv hv' z hz
  let u := fun p => v (c.symm p)
  have hi : closedBall z (3 * r) ⊆ U ∩ c.target := by
    intro p hpx
    apply ht
    rw [mem_closedBall] at hpx ⊢
    rw [mem_ball] at hz
    linarith [dist_triangle p z (c x)]
  have hj : closedBall z r ⊆ closedBall z (3 * r) :=
    closedBall_subset_closedBall (by linarith)
  have hc : ContinuousOn u (closedBall z (3 * r)) :=
    hv.comp_continuousOn (c.continuousOn_symm.mono (fun _ ha => (hi ha).2))
  have ha := h v W hR hv hv'
  constructor
  · have hm := native_trace_mean ρ (fun p => -u p) z (3 * r) L (by positivity) hL
      hc.neg (fun p hpx => (ha p (hi (ball_subset_closedBall hpx))).1)
    rw [integral_neg, Measure.addHaar_real_ball_center ρ z] at hm
    rw [Measure.addHaar_real_ball_center ρ (c x)]
    change (∫ p in ball z (3 * r), u p ∂ρ) ≤ ρ.real (ball (0 : E) (3 * r)) * (1 + u z)
    linarith only [hm, mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ ρ.real (ball (0 : E) (3 * r)) from measureReal_nonneg)]
  · intro hmax
    have hm := native_trace_mean ρ (fun p => Real.exp (-P * (W - u p))) z r L hr hL
      (by have := hc.mono hj; fun_prop)
      (fun p hpx => (ha p (hi (hj (ball_subset_closedBall hpx)))).2)
    change u z = W at hmax
    rw [hmax, sub_self, mul_zero, Real.exp_zero, Measure.addHaar_real_ball_center ρ z] at hm
    rw [Measure.addHaar_real_ball_center ρ (c x)]
    refine le_trans ?_ hm
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_trace_mean))
run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_trace_oscillation))

end DifferentialGeometry.PDE.RicciFlow
end
