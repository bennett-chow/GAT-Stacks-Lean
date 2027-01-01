/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogScale

/-! # Smooth scalar tests and the mass of a band -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A fixed derivative constant works for every anchor, interval
width, observable and pair of finite comparison measures. -/
def nativeBandLawContract : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ {F : Type*} [MeasurableSpace F] (μ ν : Measure F)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : F → ℝ) (a δ e : ℝ),
    Measurable f → 0 < δ →
    (∀ (ψ : ℝ → ℝ) (D : ℝ), ContDiff ℝ ∞ ψ → 0 ≤ D →
      (∀ t, ψ t ∈ Icc (0 : ℝ) 1) → (∀ t, |deriv ψ t| ≤ D) →
      (∫ x, ψ (f x) ∂μ) ≤ (∫ x, ψ (f x) ∂ν) + D * e) →
    μ.real {x | |f x - a| ≤ δ / 2} - K * e / δ ≤ ν.real {x | |f x - a| < δ}

private theorem smooth_interval :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a δ : ℝ, 0 < δ → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, |deriv ψ t| ≤ K / δ) ∧
      (∀ t, |t - a| ≤ δ / 2 → ψ t = 1) ∧ (∀ t, δ ≤ |t - a| → ψ t = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨K, hK⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous
    (b.contDiff (n := 1)).continuous_deriv_one
  refine ⟨K, (norm_nonneg _).trans (hK 0), ?_⟩
  intro a δ hd
  let g := fun t : ℝ => (t - a) / δ
  refine ⟨b ∘ g, b.contDiff.comp (by unfold g; fun_prop), fun _ => ⟨b.nonneg, b.le_one⟩,
    ?_, ?_, ?_⟩
  · intro t
    have hg : HasDerivAt g (1 / δ) t := ((hasDerivAt_id' t).sub_const a).div_const δ
    have hb := (b.contDiff (n := 1)).differentiable one_ne_zero (g t)
    rw [(hb.hasDerivAt.comp t hg).deriv, abs_mul, abs_div, abs_one, abs_of_pos hd,
      ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (by simpa using hK (g t)) hd.le
  · intro t ht
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    change |(t - a) / δ| ≤ 1 / 2
    rw [abs_div, abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (by linarith)
  · intro t ht
    apply b.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs]
    change 1 ≤ |(t - a) / δ|
    rwa [abs_div, abs_of_pos hd, one_le_div hd]

/-- Test with one rescaled bump between the closed half-width interval
and the open full-width interval. -/
theorem native_band_law : nativeBandLawContract := by
  obtain ⟨K, hK, cut⟩ := smooth_interval
  refine ⟨K, hK, ?_⟩
  intro F _ μ ν _ _ f a δ e hf hd h
  obtain ⟨ψ, hs, hψ, hdψ, hi, ho⟩ := cut a δ hd
  let U := {x | |f x - a| ≤ δ / 2}
  let V := {x | |f x - a| < δ}
  have hm := (hf.sub (measurable_const (a := a))).abs
  have hu : MeasurableSet U := measurableSet_le hm measurable_const
  have hv : MeasurableSet V := measurableSet_lt hm measurable_const
  have hint (ρ : Measure F) [IsFiniteMeasure ρ] : Integrable (fun x => ψ (f x)) ρ := by
    apply (integrable_const (1 : ℝ)).mono' (hs.continuous.measurable.comp hf).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hψ (f x)).1]
      exact (hψ (f x)).2
  have hl : μ.real U ≤ ∫ x, ψ (f x) ∂μ := by
    rw [← integral_indicator_one hu]
    apply integral_mono ((integrable_const _).indicator hu) (hint μ)
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (hi _ hx).ge
    · rw [indicator_of_notMem hx]
      exact (hψ _).1
  have hr : (∫ x, ψ (f x) ∂ν) ≤ ν.real V := by
    rw [← integral_indicator_one hv]
    apply integral_mono (hint ν) ((integrable_const _).indicator hv)
    intro x
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx]
      exact (hψ _).2
    · rw [indicator_of_notMem hx]
      exact (ho _ (le_of_not_gt hx)).le
  have hx := h ψ _ hs (div_nonneg hK hd.le) hψ hdψ
  rw [div_mul_eq_mul_div] at hx
  exact sub_le_iff_le_add.mpr (hl.trans (hx.trans (add_le_add_left hr _)))

end DifferentialGeometry.PDE.RicciFlow
end
