/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Topology
import RicciFlow.Geometry.Flow.RicciFlow.NativeBallMean

/-! # Avoiding the analytic deletion on real chords -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- At a regular starting point only finitely many unit phases can
lead to a chord inside the ball meeting the analytic zero set. -/
def nativeRegularChordsContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (y : E) (r : ℝ) (f : E → ℂ), AnalyticOnNhd ℂ f (Metric.closedBall y r) →
    ∀ p ∈ Metric.ball y r, f p ≠ 0 → ∀ d : E,
    ∀ᶠ z in codiscreteWithin (Metric.sphere (0 : ℂ) 1),
      p + z • d ∈ Metric.ball y r →
      ∀ t ∈ Icc (0 : ℝ) 1, f (p + ((t : ℂ) * z) • d) ≠ 0

open Metric

/-- Intersect the parameter disc with the inverse image of the
closed chart ball. This avoids evaluating the analytic separator
outside its domain and also works when d vanishes. -/
theorem native_regular_chords : nativeRegularChordsContract := by
  intro E _ _ y r f hf p hp hfp d
  let L := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight d
  let u : ℂ → E := fun z => p + z • d
  let K := closedBall (0 : ℂ) 1 ∩ u ⁻¹' closedBall y r
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_closedBall.preimage (by unfold u; fun_prop))
  have hv : Convex ℝ K :=
    (convex_closedBall _ _).inter
      (((convex_closedBall y r).translate_preimage_right p).linear_preimage (L.restrictScalars ℝ))
  have han : AnalyticOnNhd ℂ (f ∘ u) K := by
    intro z hz
    exact (hf (u z) hz.2).comp (by unfold u; fun_prop)
  have h0 : (0 : ℂ) ∈ K :=
    ⟨mem_closedBall_self zero_le_one, by simpa [u] using ball_subset_closedBall hp⟩
  have hne : ∀ᶠ z in codiscreteWithin K, f (u z) ≠ 0 := by
    rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected hv.isPreconnected with h | h
    · exact False.elim (hfp (by simpa [u] using h h0))
    · exact h
  let Z := K \ {z | f (u z) ≠ 0}
  have hfin : Z.Finite := hc.finite_sdiff_of_mem_codiscreteWithin hne
  let phase : ℂ → ℂ := fun w => w / (‖w‖ : ℂ)
  filter_upwards [self_mem_codiscreteWithin (sphere (0 : ℂ) 1),
    compl_finite_mem_codiscreteWithin (hfin.image phase)] with z hz hnot
  intro hq t ht
  have hzn : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
  by_cases ht0 : t = 0
  · simpa [ht0] using hfp
  have hn : ‖(t : ℂ) * z‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, hzn, mul_one]
  have hmem : (t : ℂ) * z ∈ K := by
    refine ⟨by rw [mem_closedBall, dist_zero_right, hn]; exact ht.2, ?_⟩
    have hline := (convex_ball y r).add_smul_sub_mem hp hq ht
    rw [add_sub_cancel_left] at hline
    change p + ((t : ℂ) * z) • d ∈ closedBall y r
    rw [mul_smul]
    exact ball_subset_closedBall hline
  intro hzero
  apply hnot
  refine ⟨(t : ℂ) * z, ⟨hmem, fun h => h hzero⟩, ?_⟩
  unfold phase
  rw [hn, mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast ht0)]

end DifferentialGeometry.PDE.RicciFlow
end
