/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Rearrangement.StrictDistribution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The distribution radius from actual superlevel volume -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
namespace RicciFlow.Analysis.Rearrangement

/-- The volume of the canonical Euclidean unit ball is a strictly positive
finite real constant, including in dimension zero. -/
theorem real_unitBall_volume_pos (n : ℕ) :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume ⟨0, by simp⟩) measure_ball_lt_top.ne

/-- The actual distribution radius, normalized by the actual n-dimensional
Euclidean unit-ball volume. Its geometric use is on nonnegative levels of a
compactly supported function, where the superlevel measure is proved finite. -/
def distributionRadius {X : Type*} [MeasurableSpace X] (n : ℕ)
    (μ : Measure X) (u : X → ℝ) (s : ℝ) : ℝ :=
  (μ.real {x | s < u x} / volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^
    (1 / (n : ℝ))

theorem distributionRadius_nonneg {X : Type*} [MeasurableSpace X] (n : ℕ)
    (μ : Measure X) (u : X → ℝ) (s : ℝ) : 0 ≤ distributionRadius n μ u s :=
  Real.rpow_nonneg (div_nonneg measureReal_nonneg (real_unitBall_volume_pos n).le) _

/-- Raising the normalized radius to the dimension recovers the exact
superlevel real volume divided by the Euclidean unit-ball volume. -/
theorem distributionRadius_pow {X : Type*} [MeasurableSpace X] {n : ℕ} (hn : 0 < n)
    (μ : Measure X) (u : X → ℝ) (s : ℝ) :
    distributionRadius n μ u s ^ n =
      μ.real {x | s < u x} / volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [distributionRadius, ← Real.rpow_mul_natCast
    (div_nonneg measureReal_nonneg (real_unitBall_volume_pos n).le),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]

/-- Above a pointwise upper bound, the actual positive-dimensional radius is zero. -/
theorem distributionRadius_eq_zero_of_forall_le {X : Type*} [MeasurableSpace X]
    {n : ℕ} (hn : 0 < n) (μ : Measure X) {u : X → ℝ} {s : ℝ}
    (hu : ∀ x, u x ≤ s) : distributionRadius n μ u s = 0 := by
  have he : {x | s < u x} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact not_lt_of_ge (hu x)
  have hp : (1 / (n : ℝ)) ≠ 0 := by positivity
  simp only [distributionRadius, he, measureReal_empty, zero_div]
  exact Real.zero_rpow hp

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

omit [BorelSpace X] in
/-- The radius of a compactly supported function is antitone through all
nonnegative levels; jumps are permitted. -/
theorem antitoneOn_distributionRadius (n : ℕ) {u : X → ℝ} (hc : HasCompactSupport u) :
    AntitoneOn (distributionRadius n μ u) (Ici 0) := by
  intro a ha b hb hab
  apply Real.rpow_le_rpow (div_nonneg measureReal_nonneg (real_unitBall_volume_pos n).le)
  · exact div_le_div_of_nonneg_right (antitoneOn_real_superlevel μ hc ha hb hab)
      (real_unitBall_volume_pos n).le
  · positivity

/-- Right continuity of the actual radius follows from strict-superlevel
continuity, including jumps from positive-volume level sets on the other side. -/
theorem continuousWithinAt_distributionRadius (n : ℕ) {u : X → ℝ}
    (hu : Continuous u) (hc : HasCompactSupport u) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousWithinAt (distributionRadius n μ u) (Ici s) s :=
  ((continuousWithinAt_real_superlevel μ hu hc hs).div_const _).rpow_const
    (Or.inr (by positivity))

omit [BorelSpace X] in
/-- Every nonempty nonnegative strict superlevel has strictly positive radius
when the source measure is positive on nonempty open sets. -/
theorem distributionRadius_pos [μ.IsOpenPosMeasure] (n : ℕ) {u : X → ℝ}
    (hu : Continuous u) (hc : HasCompactSupport u) {s : ℝ} (hs : 0 ≤ s)
    (hne : ∃ x, s < u x) : 0 < distributionRadius n μ u s :=
  Real.rpow_pos_of_pos (div_pos (real_superlevel_pos μ hu hc hs hne)
    (real_unitBall_volume_pos n)) _

omit [BorelSpace X] in
/-- The Euclidean ball of the actual distribution radius has exactly the
original superlevel measure. Finiteness and the zero-volume case are explicit. -/
theorem volume_ball_distributionRadius {n : ℕ} (hn : 0 < n) {u : X → ℝ}
    (hc : HasCompactSupport u) {s : ℝ} (hs : 0 ≤ s) :
    volume (ball (0 : EuclideanSpace ℝ (Fin n)) (distributionRadius n μ u s)) =
      μ {x | s < u x} := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [Measure.addHaar_ball volume 0 (distributionRadius_nonneg n μ u s),
    finrank_euclideanSpace, Fintype.card_fin, distributionRadius_pow hn,
    ENNReal.ofReal_div_of_pos (real_unitBall_volume_pos n)]
  rw [measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_superlevel_lt_top μ hc hs).ne,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  exact ENNReal.div_mul_cancel
    (isOpen_ball.measure_ne_zero volume ⟨0, by simp⟩) measure_ball_lt_top.ne

end RicciFlow.Analysis.Rearrangement
