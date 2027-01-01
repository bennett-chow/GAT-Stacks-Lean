/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryRegularPolygon
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform oscillation from the actual regular two-segment paths -/

noncomputable section
open Set Metric MeasureTheory AffineMap
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- A coordinate derivative bound on the open regular complement gives a
uniform oscillation bound up to its deleted set. No derivative or continuity
on the deleted set is assumed. -/
theorem regular_ball_oscillation_of_cubic_tubes
    (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} {C δ : ℝ}
    (hδ : 0 < δ)
    (tube : ∀ r, 0 < r → r < δ → μ (thickening r S) < ⊤ ∧
      μ.real (thickening r S) ≤ C * r ^ 3)
    {c p q : E} {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (hp : p ∈ ball c R \ S) (hq : q ∈ ball c R \ S)
    {f : E → ℝ}
    (hf : ∀ x ∈ ball c R \ S, DifferentiableAt ℝ f x)
    (bound : ∀ x ∈ ball c R \ S, ‖fderiv ℝ f x‖ ≤ A) :
    dist (f p) (f q) ≤ 4 * A * R := by
  obtain ⟨m, hm, legp, legq, length⟩ :=
    exists_two_segment_regular_path_of_cubic_tubes μ hδ tube hR hp.1 hq.1 hp.2 hq.2
  have leg (z : E) (hz : ∀ t ∈ Icc (0 : ℝ) 1,
      lineMap z m t ∈ ball c R \ S) : dist (f z) (f m) ≤ A * dist z m := by
    have inclusion : segment ℝ z m ⊆ ball c R \ S := by
      rw [segment_eq_image_lineMap]
      rintro x ⟨t, ht, rfl⟩
      exact hz t ht
    have estimate := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => hf x (inclusion hx)) (fun x hx => bound x (inclusion hx))
      (convex_segment z m) (left_mem_segment ℝ z m) (right_mem_segment ℝ z m)
    simpa only [dist_eq_norm'] using estimate
  have bp := leg p legp
  have bq : dist (f m) (f q) ≤ A * dist m q := by
    rw [dist_comm (f m) (f q), dist_comm m q]
    exact leg q legq
  calc
    dist (f p) (f q) ≤ dist (f p) (f m) + dist (f m) (f q) := dist_triangle _ _ _
    _ ≤ A * (dist p m + dist m q) := by nlinarith [bp, bq]
    _ ≤ A * (4 * R) := mul_le_mul_of_nonneg_left length.le hA
    _ = 4 * A * R := by ring

end RicciFlow.VolumeDichotomy.Closing
