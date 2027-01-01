/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Localization of rectangle sampling to ordinary product Lebesgue measure -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal ProbabilityTheory
namespace BryantBlueprint.SphericalEnd

/-- A compact family whose probability vanishes under all bounded Lebesgue
sampling laws has ordinary product Lebesgue measure zero. Conditional uniform
laws on a single bounded box containing the family suffice. -/
theorem compact_rectangle_volume_zero_of_sampling
    {V : Set (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ × ℝ)} (hV : IsCompact V)
    (hn : ∀ (m : Measure (EuclideanSpace ℝ (Fin 3))) (v : Measure ℝ),
      ∀ [IsProbabilityMeasure m] [IsProbabilityMeasure v], m ≪ volume → v ≪ volume →
      ∀ d : ℝ≥0, (∀ W, (m.prod v) W ≤ (d:ℝ≥0∞) * (volume.prod volume) W) →
        (m.prod (v.prod (v.prod v))) V = 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ × ℝ × ℝ)) V = 0 := by
  let Z := EuclideanSpace ℝ (Fin 3)
  obtain ⟨R, hR, hsub⟩ := hV.isBounded.subset_closedBall_lt 0 ((0:Z), (0:ℝ), (0:ℝ), (0:ℝ))
  let U := closedBall (0:Z) R
  let W := closedBall (0:ℝ) R
  let A := (volume U)⁻¹
  let B := (volume W)⁻¹
  let m := ProbabilityTheory.cond (volume : Measure Z) U
  let v := ProbabilityTheory.cond (volume : Measure ℝ) W
  have hu₀ : volume U ≠ 0 := (measure_closedBall_pos volume _ hR).ne'
  have hw₀ : volume W ≠ 0 := (measure_closedBall_pos volume _ hR).ne'
  have huTop : volume U ≠ ∞ := measure_closedBall_lt_top.ne
  have hwTop : volume W ≠ ∞ := measure_closedBall_lt_top.ne
  let : IsProbabilityMeasure m := cond_isProbabilityMeasure_of_finite hu₀ huTop
  let : IsProbabilityMeasure v := cond_isProbabilityMeasure_of_finite hw₀ hwTop
  have hm : m ≪ volume := (Measure.AbsolutelyContinuous.rfl.smul_left A).trans
    Measure.restrict_le_self.absolutelyContinuous
  have hv : v ≪ volume := (Measure.AbsolutelyContinuous.rfl.smul_left B).trans
    Measure.restrict_le_self.absolutelyContinuous
  have hA : A ≠ ∞ := ENNReal.inv_ne_top.mpr hu₀
  have hB : B ≠ ∞ := ENNReal.inv_ne_top.mpr hw₀
  have hd : A*B ≠ ∞ := ENNReal.mul_ne_top hA hB
  have hmv : m.prod v = (A*B) • (volume.prod volume).restrict (U ×ˢ W) := by
    simp only [m, v, ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.prod_restrict, smul_smul, A, B]
    rw [mul_comm]
  have hz := hn m v hm hv (A*B).toNNReal (fun S => by
    rw [hmv, Measure.smul_apply, smul_eq_mul, ENNReal.coe_toNNReal hd]
    exact mul_le_mul_right (Measure.restrict_le_self S) _)
  have hsub' : V ⊆ U ×ˢ (W ×ˢ (W ×ˢ W)) := by
    simpa only [U, W, closedBall_prod_same] using hsub
  have hfull : m.prod (v.prod (v.prod v)) =
      (A*(B*(B*B))) • volume.restrict (U ×ˢ (W ×ˢ (W ×ˢ W))) := by
    simp only [m, v, ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.prod_restrict, smul_smul, A, B]
    congr 1
    ac_rfl
  rw [hfull, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hV.measurableSet,
    inter_eq_left.mpr hsub'] at hz
  have hz' : A*(B*(B*B)) ≠ 0 := by
    have hA' : A ≠ 0 := ENNReal.inv_ne_zero.mpr huTop
    have hB' : B ≠ 0 := ENNReal.inv_ne_zero.mpr hwTop
    exact mul_ne_zero hA' (mul_ne_zero hB' (mul_ne_zero hB' hB'))
  exact (mul_eq_zero.mp hz).resolve_left hz'

end BryantBlueprint.SphericalEnd
