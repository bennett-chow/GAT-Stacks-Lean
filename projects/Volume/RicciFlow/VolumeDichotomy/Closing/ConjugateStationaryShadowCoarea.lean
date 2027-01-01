/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryShadowOccupation
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryShadowAffineMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The actual spatial tube-occupation bound by Tonelli and the affine Jacobian -/

noncomputable section
open Set Metric MeasureTheory AffineMap
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Parameter length spent by the fixed-pole segment in a spatial tube. -/
def radialTubeOccupation (p : E) (η r : ℝ) (S : Set E) (q : E) : ℝ≥0∞ :=
  ((volume : Measure ℝ).restrict (Icc η 1))
    ((fun t : ℝ => lineMap p q t) ⁻¹' thickening r S)

omit [FiniteDimensional ℝ E] in
private theorem measurableSet_segment_tube (p : E) (r : ℝ) (S : Set E) :
    MeasurableSet {z : E × ℝ | lineMap p z.1 z.2 ∈ thickening r S} := by
  have cont : Continuous (fun z : E × ℝ => lineMap p z.1 z.2) := by
    simp_rw [lineMap_apply_module]
    fun_prop
  exact isOpen_thickening.measurableSet.preimage cont.measurable

omit [FiniteDimensional ℝ E] in
theorem radialTubeOccupation_eq_parameter_volume (p q : E) (η r : ℝ) (S : Set E) :
    radialTubeOccupation p η r S q =
      volume {s : ℝ | s ∈ Icc η 1 ∧ lineMap p q s ∈ thickening r S} := by
  have measurableTube : MeasurableSet
      ((fun t : ℝ => lineMap p q t) ⁻¹' thickening r S) := by
    have cont : Continuous (fun t : ℝ => lineMap p q t) := by
      simp_rw [lineMap_apply_module]
      fun_prop
    exact isOpen_thickening.measurableSet.preimage cont.measurable
  rw [radialTubeOccupation, Measure.restrict_apply measurableTube]
  congr 1
  ext s
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_comm]

omit [FiniteDimensional ℝ E] in
theorem radialTubeOccupation_hit_lower_bound (p q : E) {S : Set E} {L r η t : ℝ}
    (hL : 0 ≤ L) (length : dist p q ≤ L) (hr : 0 < r)
    (step : r / (L + 1) ≤ η) (ht : t ∈ Icc (2 * η) 1)
    (hit : lineMap p q t ∈ S) :
    ENNReal.ofReal (r / (L + 1)) ≤ radialTubeOccupation p η r S q := by
  rw [radialTubeOccupation_eq_parameter_volume]
  exact segment_hit_tube_occupation_lower_bound p q hL length hr step ht hit

omit [FiniteDimensional ℝ E] in
theorem radialTubeOccupation_measurable (p : E) (η r : ℝ) (S : Set E) :
    Measurable (radialTubeOccupation p η r S) := by
  exact measurable_measure_prodMk_left
    (ν := (volume : Measure ℝ).restrict (Icc η 1))
    (measurableSet_segment_tube p r S)

/-- Ordinary spatial Haar volume is used throughout. Tonelli and the exact
segment Jacobian control total occupation on the whole endpoint space, without
any distinguished or transition probability measure comparison. -/
theorem lintegral_radialTubeOccupation_le
    (μ : Measure E) [μ.IsAddHaarMeasure] (p : E) {η : ℝ} (hη : 0 < η)
    (r : ℝ) (S : Set E) :
    (∫⁻ q, radialTubeOccupation p η r S q ∂μ) ≤
      ENNReal.ofReal ((η ^ Module.finrank ℝ E)⁻¹) * μ (thickening r S) := by
  let ν := (volume : Measure ℝ).restrict (Icc η 1)
  let H : Set (E × ℝ) := {z | lineMap p z.1 z.2 ∈ thickening r S}
  have hH : MeasurableSet H := measurableSet_segment_tube p r S
  have swap : (∫⁻ q, radialTubeOccupation p η r S q ∂μ) =
      ∫⁻ t, μ ((fun q : E => lineMap p q t) ⁻¹' thickening r S) ∂ν := by
    calc
      _ = μ.prod ν H := (Measure.prod_apply hH).symm
      _ = _ := Measure.prod_apply_symm hH
  have factor (t : ℝ) (ht : t ∈ Icc η 1) :
      μ ((fun q : E => lineMap p q t) ⁻¹' thickening r S) ≤
        ENNReal.ofReal ((η ^ Module.finrank ℝ E)⁻¹) * μ (thickening r S) := by
    have tp : 0 < t := hη.trans_le ht.1
    rw [segment_slice_preimage_measure μ p tp.ne']
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_pos (inv_pos.mpr (pow_pos tp _))]
    apply (inv_le_inv₀ (pow_pos tp _) (pow_pos hη _)).2
    exact pow_le_pow_left₀ hη.le ht.1 _
  have band : ν univ ≤ 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    calc
      ENNReal.ofReal (1 - η) ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 := ENNReal.ofReal_one
  rw [swap]
  calc
    _ ≤ ∫⁻ _t, ENNReal.ofReal ((η ^ Module.finrank ℝ E)⁻¹) *
        μ (thickening r S) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact factor t ht
    _ = (ENNReal.ofReal ((η ^ Module.finrank ℝ E)⁻¹) *
        μ (thickening r S)) * ν univ := by simp only [lintegral_const]
    _ ≤ (ENNReal.ofReal ((η ^ Module.finrank ℝ E)⁻¹) *
        μ (thickening r S)) * 1 := mul_le_mul_right band _
    _ = _ := mul_one _

end RicciFlow.VolumeDichotomy.Closing
