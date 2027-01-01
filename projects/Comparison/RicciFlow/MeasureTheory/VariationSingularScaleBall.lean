/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.VariationSingularScale
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Variation estimates at limiting radii of metric balls

The singular scale uses open balls. Approaching a radius from above yields
closed balls. Only the weighted mass needs a null sphere to transfer the
result back to the open ball.
-/

noncomputable section

open Filter Set Metric Topology
open scoped ENNReal

namespace MeasureTheory

variable {X J : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- At or above the infimum, the variation estimate holds on the closed ball
if some larger ball has finite weighted mass and the radius is below the cap. -/
theorem variation_bound_closedBall_of_singularScale_le [OpensMeasurableSpace X]
    (x : X) (V W : J → Measure X) (δ : ℝ) {s R : ℝ} (hR : 0 ≤ R)
    (hs : variationSingularScale (ball x) V W δ R ≤ s) (hsR : s < R) (j : J)
    (hfin : ∃ r > s, W j (ball x r) ≠ ∞) :
    ENNReal.ofReal (s ^ 2) * V j (closedBall x s) ≤ ENNReal.ofReal δ * W j (closedBall x s) := by
  have hs₀ := (variationSingularScale_bounds (ball x) V W δ hR).1.trans hs
  have hlim : Tendsto (fun r => W j (ball x r)) (𝓝[>] s) (𝓝 (W j (closedBall x s))) := by
    rw [← biInter_gt_ball]
    exact tendsto_measure_biInter_gt (fun _ _ => isOpen_ball.nullMeasurableSet)
      (fun _ _ _ h => ball_subset_ball h) hfin
  apply ge_of_tendsto (ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top))
  have hlt : ∀ᶠ r in 𝓝[>] s, r < R := nhdsWithin_le_nhds (gt_mem_nhds hsR)
  filter_upwards [self_mem_nhdsWithin, hlt] with r hsr hrR
  have hsr' : s < r := hsr
  apply le_trans _ (variation_bound_of_singularScale_lt (ball x) V W δ hR (hs.trans_lt hsr') hrR j)
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs₀ hsr'.le 2))
    (measure_mono (closedBall_subset_ball hsr'))

/-- At a radius with null weighted sphere, the original open-ball inequality
holds even when the radius is exactly the singular scale. -/
theorem variation_bound_ball_of_singularScale_le [OpensMeasurableSpace X]
    (x : X) (V W : J → Measure X) (δ : ℝ) {s R : ℝ} (hR : 0 ≤ R)
    (hs : variationSingularScale (ball x) V W δ R ≤ s) (hsR : s < R) (j : J)
    (hfin : ∃ r > s, W j (ball x r) ≠ ∞) (hnull : W j (sphere x s) = 0) :
    ENNReal.ofReal (s ^ 2) * V j (ball x s) ≤ ENNReal.ofReal δ * W j (ball x s) := by
  have h := variation_bound_closedBall_of_singularScale_le x V W δ hR hs hsR j hfin
  have heq : W j (ball x s) = W j (closedBall x s) := by
    rw [← closedBall_sdiff_sphere, measure_sdiff_null hnull]
  rw [heq]
  exact (mul_le_mul' le_rfl (measure_mono ball_subset_closedBall)).trans h

/-- At the cap, approach from smaller good radii. Open balls exhaust the cap
ball, so no condition on the measure of its sphere is needed. -/
theorem variation_bound_ball_at_cap_of_singularScale_lt
    (x : X) (V W : J → Measure X) (δ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hs : variationSingularScale (ball x) V W δ R < R) (j : J) :
    ENNReal.ofReal (R ^ 2) * V j (ball x R) ≤ ENNReal.ofReal δ * W j (ball x R) := by
  have hpos := (variationSingularScale_bounds (ball x) V W δ hR).1.trans_lt hs
  have hvol : Tendsto (fun r => V j (ball x r)) (𝓝[<] R) (𝓝 (V j (ball x R))) := by
    apply (tendsto_comp_coe_Iio_atTop (a := R)).mp
    have hmono : Monotone (fun r : Iio R => ball x (r : ℝ)) := fun _ _ h => ball_subset_ball h
    have hsets : (⋃ r : Iio R, ball x (r : ℝ)) = ball x R := by
      ext y
      constructor
      · intro hy
        obtain ⟨r, hr⟩ := mem_iUnion.mp hy
        exact (ball_subset_ball r.property.le) hr
      · intro hy
        obtain ⟨r, hyr, hrR⟩ := exists_between (mem_ball.mp hy)
        exact mem_iUnion.mpr ⟨⟨r, hrR⟩, mem_ball.mpr hyr⟩
    rw [← hsets]
    exact tendsto_measure_iUnion_atTop hmono
  have hsq : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 2)) (𝓝[<] R) (𝓝 _) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_id.pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  apply le_of_tendsto (ENNReal.Tendsto.mul hsq
    (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hpos)).ne') hvol (Or.inr ENNReal.ofReal_ne_top))
  have hgood : ∀ᶠ r in 𝓝[<] R, variationSingularScale (ball x) V W δ R < r :=
    nhdsWithin_le_nhds (lt_mem_nhds hs)
  filter_upwards [hgood, self_mem_nhdsWithin] with r hr hrR
  exact (variation_bound_of_singularScale_lt (ball x) V W δ hR hr hrR j).trans
    (mul_le_mul' le_rfl (measure_mono (ball_subset_ball (le_of_lt hrR))))

end MeasureTheory
