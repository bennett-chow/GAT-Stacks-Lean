/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.MeasureTheory.MetricVariance.Center
import RicciFlow.MeasureTheory.MetricVariance.MassBallRadius
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real

/-! # Fixed physical radii for terminal-law cores about moving source centers -/
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- One physical radius about each massive center captures the required fraction
of its entire law, uniformly over complete rows, spaces and centers. Only the
self-variance, the mass of the center ball, and the prescribed error enter it. -/
theorem exists_uniform_mass_core_radius_of_variance
    (V : ℝ≥0) (r β δ : ℝ) (hr : 0 ≤ r) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      [SecondCountableTopology X] (μ : ProbabilityMeasure X) (x : X),
        metricVariance μ.toMeasure μ.toMeasure ≤ (V : ℝ≥0∞) →
        β ≤ μ.toMeasure.real (ball x r) → 1 - δ < μ.toMeasure.real (ball x A) := by
  let α := min β δ
  have pos : 0 < α := lt_min hβ hδ
  let R := max 1 ((V : ℝ) / α) + 1
  have big : 1 < R := by dsimp [R]; linarith only [le_max_left 1 ((V : ℝ) / α)]
  have hR : 0 < R := zero_lt_one.trans big
  have small : (V : ℝ) < α * R ^ 2 := by
    have ratio : (V : ℝ) / α < R := by
      dsimp only [R]
      linarith only [le_max_right 1 ((V : ℝ) / α)]
    have first := (div_lt_iff₀ pos).mp ratio
    have second : R ≤ R ^ 2 := by nlinarith
    exact first.trans_le (by rw [mul_comm R α]; exact mul_le_mul_of_nonneg_left second pos.le)
  have bounded {a : ℝ} (low : α ≤ a) :
      (V : ℝ≥0∞) < ENNReal.ofReal a * ENNReal.ofReal R ^ 2 := by
    rw [← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (pos.le.trans low),
      ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg V.coe_nonneg).mpr
      (small.trans_le (mul_le_mul_of_nonneg_right low (sq_nonneg R)))
  refine ⟨2 * R + r, by positivity, ?_⟩
  intro X _ _ _ _ μ x variance mass
  obtain ⟨c, hc⟩ := exists_metricVariance_dirac_le μ.toMeasure
  have center := hc.trans variance
  have close : dist c x ≤ R + r :=
    dist_le_add_of_metricVariance_and_mass μ.toMeasure hR center (bounded (min_le_left _ _))
      (((ENNReal.ofReal_le_ofReal mass).trans ENNReal.ofReal_toReal_le).trans
        (measure_mono ball_subset_closedBall))
  have outside := (measure_compl_ball_le_metricVariance_div μ.toMeasure c hR).trans
    (ENNReal.div_le_div_right center _)
  have tail : μ.toMeasure (ball c R)ᶜ < ENNReal.ofReal δ := outside.trans_lt
    ((ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr
      (bounded (min_le_right _ _)))
  have realTail := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr tail
  change μ.toMeasure.real (ball c R)ᶜ < _ at realTail
  rw [measureReal_compl measurableSet_ball, probReal_univ, ENNReal.toReal_ofReal hδ.le] at realTail
  have sub : ball c R ⊆ ball x (2 * R + r) := by
    intro y hy
    change dist y c < R at hy
    change dist y x < 2 * R + r
    linarith [dist_triangle y c x]
  exact (by linarith : 1 - δ < μ.toMeasure.real (ball c R)).trans_le (measureReal_mono sub)

end RicciFlow.VolumeDichotomy
