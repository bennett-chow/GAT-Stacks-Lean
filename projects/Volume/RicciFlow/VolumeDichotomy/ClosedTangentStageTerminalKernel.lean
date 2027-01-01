/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPointedTangentStageNativeAtlas
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminalExtension

/-! # Filling the terminal pole of the prescribed interior rescaling -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable (G : MetricFlow.{u} (Iic (0 : ℝ))) (z : G.Slice ⟨0, by simp⟩)
  (c : ℝ≥0) [NeZero c]

/-- The distinguished probability of the original based rescaling has variance at
most the concentration constant times its remaining rescaled time to the pole. -/
theorem closedTangentSourcePair_distinguished_variance {H : ℝ≥0}
    (conc : G.IsHConcentrated H) (t : (closedTangentSourcePair G z c).times) :
    (closedTangentSourcePair G z c).conjugate.variance t ≤
      ENNReal.ofReal ((H : ℝ) * (0 - (t : ℝ))) := by
  let pole : Iic (0 : ℝ) := ⟨0, mem_Iic.mpr le_rfl⟩
  let P := G.pointedPastPair pole z
  let shift := -((c : ℝ)^2 * 0)
  let s := parabolicPreTime (I := P.times) (c := c) (t₀ := shift) t
  let time : Iic (0 : ℝ) := ⟨s, s.2.1⟩
  have inc := G.isometry_pointedPastPair_slice pole z s
  have row := G.map_pointedPastPair_probability pole z s
  have base : P.conjugate.variance s ≤ ENNReal.ofReal ((H : ℝ) * (0 - (s : ℝ))) := by
    have bound := conc time pole s.2.2.le z z
    have same := metricVariance_map_isometry (X := P.flow.Slice s) (Y := G.Slice time)
      (P.conjugate.probability s).toMeasure (P.conjugate.probability s).toMeasure inc
    rw [← row, same] at bound
    unfold ConjugateHeatFlow.variance
    simpa only [pole, time, edist_self, zero_pow (by decide : 2 ≠ 0), zero_add] using bound
  let := (P.flow.parabolicRescale c shift).metric t
  let := (P.flow.parabolicRescale c shift).measurableSpace t
  let := (P.flow.parabolicRescale c shift).borelSpace t
  let lift := P.flow.parabolicRescaleEquiv c shift t
  have dilation := metricVariance_map_of_edist_eq
    (P.conjugate.probability s).toMeasure (P.conjugate.probability s).toMeasure
    lift.measurable (P.flow.edist_parabolicRescaleEquiv c shift t)
  have first : (closedTangentSourcePair G z c).conjugate.variance t =
      (c : ℝ≥0∞)^2 * P.conjugate.variance s := by
    change metricVariance ((P.conjugate.probability s).map lift).toMeasure
      ((P.conjugate.probability s).map lift).toMeasure = _
    rw [ProbabilityMeasure.toMeasure_map]
    exact dilation
  rw [first]
  apply (mul_le_mul_right base _).trans_eq
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow c.coe_nonneg,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply congrArg ENNReal.ofReal
  change (c : ℝ)^2 * ((H : ℝ) * (0 - (((t : ℝ) - shift) / (c : ℝ)^2))) =
    (H : ℝ) * (0 - (t : ℝ))
  simp only [shift, mul_zero, neg_zero, sub_zero]
  have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c)
  field_simp [hc]
  ring

/-- The same strict-past pair has a concentrated one-point extension. The
isometry preserves all original negative slices, kernels and probabilities. -/
theorem exists_concentrated_tangent_stage_with_original_past {H : ℝ≥0}
    (conc : G.IsHConcentrated H) :
    let S := closedTangentSourcePair G z c
    ∃ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 ∧ R.HasSingletonSlice 0 ∧
      R.flow.IsHConcentrated H ∧ ∃ e : AEIsometry S R, e.times = Iio 0 := by
  intro S
  have past := closedTangentSourcePair_strict_past_and_concentration G z c conc
  have actual : S.times = Iio (0 : ℝ) := by
    apply Subset.antisymm _ past.1
    intro t ht
    have negative := ht.2
    change (t - -((c : ℝ)^2 * 0)) / (c : ℝ)^2 < 0 at negative
    rw [div_lt_iff₀ (sq_scale_pos (c := c))] at negative
    change t < 0
    simpa only [mul_zero, neg_zero, sub_zero, zero_mul] using negative
  obtain ⟨R, times, singleton, ⟨e, allTimes⟩, _, transfer⟩ :=
    S.exists_singletonExtension (I := Iic (0 : ℝ)) 0 (fun _ ht => mem_Iio.mp (actual.le ht))
      Subset.rfl (subset_insert _ _) (mem_Iic.mpr le_rfl)
  have full : R.times = Iic 0 := by
    rw [times, actual]
    ext t
    change (t = 0 ∨ t < 0) ↔ t ≤ 0
    exact ⟨fun h => h.elim Eq.le le_of_lt, fun h => h.eq_or_lt⟩
  let iso : AEIsometry S R := {
    times := e.times
    subset_left := e.subset_left
    subset_right := fun _ ht => (e.subset_right ht).2
    null_left := e.null_left
    null_right := by
      apply measure_mono_null _ e.null_right
      intro y hy
      exact ⟨⟨R.subset hy.1, hy.1⟩, hy.2⟩
    iso := { slice := e.iso.slice, map_kernel := e.iso.map_kernel }
    map_probability := e.map_probability }
  exact ⟨R, full, singleton, (transfer H).mpr ⟨past.2,
    closedTangentSourcePair_distinguished_variance G z c conc⟩, iso, allTimes.trans actual⟩

end RicciFlow.VolumeDichotomy
