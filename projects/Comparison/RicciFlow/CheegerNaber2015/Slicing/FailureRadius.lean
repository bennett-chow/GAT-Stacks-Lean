/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.VariationSingularScaleBall
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# The failed inequality at positive singular scale

Every threshold strictly below the scale has a failed radius between that
threshold and the scale. Continuity of open balls from below controls the
full weighted mass at the singular scale, even when the failing prefix varies.
-/

noncomputable section

open Set Filter Metric
open scoped ENNReal Topology

namespace MeasureTheory

/-- A threshold strictly below the infimum has a failed component inequality
at a radius no larger than that infimum. -/
theorem exists_failed_radius_le_variationSingularScale {X J : Type*} [MeasurableSpace X]
    (B : ℝ → Set X) (V W : J → Measure X) (δ : ℝ) {R t : ℝ} (hR : 0 ≤ R)
    (ht : 0 ≤ t) (hts : t < variationSingularScale B V W δ R) :
    ∃ r : ℝ, t ≤ r ∧ r ≤ variationSingularScale B V W δ R ∧ r < R ∧
      ∃ j, ENNReal.ofReal δ * W j (B r) < ENNReal.ofReal (r ^ 2) * V j (B r) := by
  have hn : ¬ ∀ r : ℝ, t ≤ r → r < R → ∀ j,
      ENNReal.ofReal (r ^ 2) * V j (B r) ≤ ENNReal.ofReal δ * W j (B r) := by
    intro h
    apply (not_le_of_gt hts)
    exact csInf_le ⟨0, fun _ ha => ha.1⟩ ⟨ht, h⟩
  push Not at hn
  obtain ⟨r, htr, hrR, j, hj⟩ := hn
  refine ⟨r, htr, ?_, hrR, j, hj⟩
  by_contra! hsr
  exact hj.not_ge (variation_bound_of_singularScale_lt B V W δ hR hsr hrR j)

/-- The weighted mass of an open ball at positive singular scale is bounded
by the sum of all prefix variation masses if its density is dominated by each
prefix density. No hypothesis on masses of the scale's boundary sphere is used. -/
theorem weighted_mass_le_variation_sum_at_positive_scale {X J : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [Fintype J] (x : X) (V W : J → Measure X) (F : Measure X)
    (δ : ℝ) {R : ℝ} (hR : 0 ≤ R) (L : ℝ≥0∞)
    (hdom : ∀ r : ℝ, 0 ≤ r → r < R → ∀ j, F (ball x r) ≤ L * W j (ball x r))
    (hs : 0 < variationSingularScale (ball x) V W δ R) :
    let s := variationSingularScale (ball x) V W δ R
    ENNReal.ofReal δ * F (ball x s) ≤ L * (ENNReal.ofReal (s ^ 2) * ∑ j, V j (ball x s)) := by
  let s := variationSingularScale (ball x) V W δ R
  let B := fun r : Iio s => ball x (r : ℝ)
  have hmono : Monotone B := fun _ _ hab => ball_subset_ball hab
  have hsets : (⋃ r : Iio s, B r) = ball x s := by
    ext y
    constructor
    · intro hy
      obtain ⟨r, hr⟩ := mem_iUnion.mp hy
      exact (ball_subset_ball r.property.le) hr
    · intro hy
      obtain ⟨r, hyr, hrs⟩ := exists_between (mem_ball.mp hy)
      exact mem_iUnion.mpr ⟨⟨r, hrs⟩, mem_ball.mpr hyr⟩
  have hex : F (ball x s) = ⨆ r : Iio s, F (B r) := hsets ▸ hmono.measure_iUnion
  change ENNReal.ofReal δ * F (ball x s) ≤ _
  rw [hex, ENNReal.mul_iSup]
  apply iSup_le
  intro t
  have ht : max 0 (t : ℝ) < s := max_lt hs t.property
  obtain ⟨r, htr, hrs, hrR, j, hj⟩ := exists_failed_radius_le_variationSingularScale
    (ball x) V W δ hR (le_max_left _ _) ht
  have hr0 : 0 ≤ r := (le_max_left _ _).trans htr
  have hF : F (B t) ≤ F (ball x r) := measure_mono
    (ball_subset_ball ((le_max_right _ _).trans htr))
  have hV : V j (ball x r) ≤ ∑ i, V i (ball x s) :=
    (measure_mono (ball_subset_ball hrs)).trans (Finset.single_le_sum
      (f := fun i => V i (ball x s)) (fun _ _ => bot_le) (Finset.mem_univ j))
  calc
    _ ≤ ENNReal.ofReal δ * (L * W j (ball x r)) :=
      mul_le_mul' le_rfl (hF.trans (hdom r hr0 hrR j))
    _ = L * (ENNReal.ofReal δ * W j (ball x r)) := mul_left_comm _ _ _
    _ ≤ L * (ENNReal.ofReal (r ^ 2) * V j (ball x r)) := mul_le_mul' le_rfl hj.le
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr0 hrs 2)) hV)

end MeasureTheory
