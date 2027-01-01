/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeanChart

/-! # Producing the local approximation before the bump -/

open Set MeasureTheory
open scoped ContDiff

namespace Real.IsMeanChart

variable {Y E I : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [T2Space Y] [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {D : I → LeviMean Y} {O U L : Set Y} {z : Y → E}
  {T : Y → E → Y} {a b u : Y → ℝ}

/-- The coefficient c is chosen before the desired accuracy δ. Use
the same coefficient in the lifted function, all shifted inequalities
and the correction of the smoothed function. -/
theorem approximate (h : IsMeanChart D O U L z T a b) (hu : Continuous u)
    (strict : ∀ x ∈ U, HasStrictMeans D x u) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x ∈ O, HasMeanBoundAt D c x (fun y => g (z y) - a y + c * b y)) ∧
      (∀ x ∈ O, |g (z x) - a x + c * b x - u x| ≤ δ) := by
  borelize E
  let ν : Measure E := Measure.addHaar
  have : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  obtain ⟨c, hc, r, hr, margin⟩ := uniform_translation_margin h.compact
    (fun x hx => strict x (h.regular hx)) h.larger h.shift
  have cf : ContinuousOn (fun y => u y + a y - c * b y) L :=
    (hu.continuousOn.add h.cont₁).sub (continuousOn_const.mul h.cont₂)
  obtain ⟨F, cF, rep⟩ := cf.exists_chart_extension h.coord
  have compact := h.compact.image_of_continuousOn (h.continuous.mono h.subset)
  refine ⟨c, hc, fun δ hd => ?_⟩
  obtain ⟨w, cw, kw, hw, small, smooth, err⟩ := exists_small_mean_kernel ν compact cF hr hd
  refine ⟨_, smooth, fun x hx =>
    h.convolve hu cF rep cw kw hw small smooth hx (margin x (subset_closure hx)), ?_⟩
  intro x hx
  have estimate := err (z x) (mem_image_of_mem z (subset_closure hx))
  rw [rep x (h.subset (subset_closure hx))] at estimate
  obtain ⟨lo, hi⟩ := abs_le.mp estimate
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
    [FiniteDimensional ℝ E] in
/-- Smoothness of an ambient function in the chosen centered charts
after restoring the background. -/
theorem smooth_correction {J A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {center : J → Y} {chart : J → A → Y} {x : Y} {g : E → ℝ} (c : ℝ)
    (cz : ∀ i, center i = x → ContDiffAt ℝ ∞ (z ∘ chart i) 0)
    (ha : SmoothInCharts center chart x a) (hb : SmoothInCharts center chart x b)
    (hg : ContDiff ℝ ∞ g) :
    SmoothInCharts center chart x (fun y => g (z y) - a y + c * b y) := by
  intro i hi
  exact ((hg.contDiffAt.comp 0 (cz i hi)).sub (ha i hi)).add (contDiffAt_const.mul (hb i hi))

end Real.IsMeanChart
