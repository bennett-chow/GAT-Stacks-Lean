/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-! # A homogeneous measure on a logarithmic spiral

Use accumulated mass as the parameter. The radius at mass t is √(2t).
Time s adds s to log(2t), multiplying mass by exp s. We work with
the actual Borel measure on the complex plane, including its origin.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace RicciFlow.Geometry.SurfaceMeasures

/-- Dilation by exp(s/2) with angular increment b·s/2. -/
def motion (b s : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (↑(s / 2) * (1 + ↑b * Complex.I)) * z

/-- The point with mass parameter t. Only positive parameters carry mass. -/
def point (b t : ℝ) : ℂ := motion b (Real.log (2 * t)) 1

/-- Push forward length in the mass parameter. -/
def spiral (b : ℝ) : Measure ℂ :=
  Measure.map (point b) (volume.restrict (Ioi 0))

private theorem measurable_point (b : ℝ) : Measurable (point b) := by
  unfold point motion
  apply Measurable.mul_const
  apply Measurable.cexp
  apply Measurable.mul_const
  apply Complex.continuous_ofReal.measurable.comp
  apply Measurable.div_const
  apply Measurable.log
  exact measurable_const.mul measurable_id

private theorem mass (b : ℝ) {E : Set ℂ} (h : MeasurableSet E) :
    spiral b E = volume (point b ⁻¹' E ∩ Ioi 0) := by
  rw [spiral, Measure.map_apply (measurable_point b) h,
    Measure.restrict_apply (measurable_point b h)]

-- BEGIN READER motion_add
theorem motion_add (b s u : ℝ) (z : ℂ) :
    motion b (s + u) z = motion b s (motion b u z) := by
  unfold motion
  rw [add_div, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]
-- END READER motion_add

private theorem reverse (b s : ℝ) (z : ℂ) :
    motion b (-s) (motion b s z) = z := by
  rw [← motion_add, neg_add_cancel]
  simp [motion]

-- BEGIN READER motion_point
theorem motion_point (b s : ℝ) {t : ℝ} (ht : 0 < t) :
    motion b s (point b t) = point b (Real.exp s * t) := by
  unfold point
  rw [mul_left_comm (2 : ℝ), Real.log_mul (Real.exp_ne_zero s) (by positivity),
    Real.log_exp, motion_add]
-- END READER motion_point

-- BEGIN READER spiral_image
theorem spiral_image (b s : ℝ) {E : Set ℂ} (hE : MeasurableSet E) :
    spiral b (motion b s '' E) = ENNReal.ofReal (Real.exp s) * spiral b E := by
  have rev : Function.RightInverse (motion b (-s)) (motion b s) := by
    intro z
    simpa using reverse b (-s) z
  rw [image_eq_preimage_of_inverse (reverse b s) rev]
  have hm : Measurable (motion b (-s)) := measurable_const.mul measurable_id
  have h : point b ⁻¹' (motion b (-s) ⁻¹' E) ∩ Ioi 0 =
      (Real.exp (-s) * ·) ⁻¹' (point b ⁻¹' E ∩ Ioi 0) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mul_pos_iff_of_pos_left (Real.exp_pos _)]
    by_cases ht : 0 < t
    · rw [motion_point b _ ht]
    · simp [ht]
  rw [mass b (hm hE), h, Real.volume_preimage_mul_left (Real.exp_ne_zero _),
    Real.exp_neg, inv_inv, abs_of_pos (Real.exp_pos _), mass b hE]
-- END READER spiral_image

-- BEGIN READER radius_sq
theorem radius_sq (b : ℝ) {t : ℝ} (ht : 0 < t) : ‖point b t‖ ^ 2 = 2 * t := by
  simp only [point, motion, mul_one, Complex.norm_exp, Complex.mul_re, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
    mul_zero, zero_mul, sub_zero, add_zero]
  rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by positivity)]
-- END READER radius_sq

-- BEGIN READER spiral_point
theorem spiral_point (b : ℝ) (z : ℂ) : spiral b {z} = 0 := by
  rw [mass b (measurableSet_singleton _)]
  apply measure_mono_null _ (measure_singleton (‖z‖ ^ 2 / 2))
  intro t ht
  have e : point b t = z := ht.1
  rw [mem_singleton_iff, ← e, radius_sq b ht.2]
  ring
-- END READER spiral_point

private theorem radius_le (b : ℝ) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    ‖point b t‖ ≤ r ↔ t ≤ r ^ 2 / 2 := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hr (by decide : 2 ≠ 0), radius_sq b ht]
  constructor <;> intro h <;> linarith

-- BEGIN READER spiral_annulus
theorem spiral_annulus (b : ℝ) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    spiral b {z | l < ‖z‖ ∧ ‖z‖ ≤ r} = ENNReal.ofReal (r ^ 2 / 2 - l ^ 2 / 2) := by
  have hm : MeasurableSet {z : ℂ | l < ‖z‖ ∧ ‖z‖ ≤ r} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  rw [mass b hm, ← Real.volume_Ioc]
  congr 1
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioi, mem_Ioc]
  by_cases ht : 0 < t
  · rw [← not_le, radius_le b ht hl, not_le, radius_le b ht hr, and_iff_left ht]
  · have h : ¬ l ^ 2 / 2 < t := not_lt.mpr ((not_lt.mp ht).trans (by positivity))
    simp [ht, h]
-- END READER spiral_annulus

-- BEGIN READER spiral_window
theorem spiral_window (b s : ℝ) :
    let r := Real.exp (s / 2) / 3
    spiral b {z | r / 2 < ‖z‖ ∧ ‖z‖ ≤ r} = ENNReal.ofReal (Real.exp s / 24) := by
  dsimp
  rw [spiral_annulus b (by positivity) (by positivity)]
  have e : Real.exp s = Real.exp (s / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [e]
  congr 1
  ring
-- END READER spiral_window

-- BEGIN READER spiral_disk
theorem spiral_disk (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    spiral b (Metric.closedBall 0 r) = ENNReal.ofReal (r ^ 2 / 2) := by
  rw [mass b measurableSet_closedBall, ← sub_zero (r ^ 2 / 2), ← Real.volume_Ioc]
  congr 1
  ext t
  simp only [mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right,
    mem_Ioi, mem_Ioc]
  by_cases ht : 0 < t
  · rw [radius_le b ht hr, and_comm]
  · simp [ht]
-- END READER spiral_disk

-- BEGIN READER spiral_locallyFinite
theorem spiral_locallyFinite (b : ℝ) : IsLocallyFiniteMeasure (spiral b) := by
  refine ⟨fun z => ⟨Metric.closedBall 0 (‖z‖ + 1), ?_, ?_⟩⟩
  · apply Metric.closedBall_mem_nhds_of_mem
    simp [Metric.mem_ball]
  · rw [spiral_disk b (by positivity)]
    exact ENNReal.ofReal_lt_top
-- END READER spiral_locallyFinite

private theorem norm_rigid (b : ℝ) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ E : Set ℂ, MeasurableSet E → spiral b ((c * ·) ⁻¹' E) = spiral b E) :
    ‖c‖ = 1 := by
  have pos := norm_pos_iff.mpr hc
  have eq : (c * ·) ⁻¹' Metric.closedBall 0 ‖c‖ = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, norm_mul]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ pos : ‖c‖ * ‖z‖ ≤ ‖c‖ * 1 ↔ ‖z‖ ≤ 1)
  have e := h _ (measurableSet_closedBall (x := 0) (ε := ‖c‖))
  rw [eq, spiral_disk b (by norm_num), spiral_disk b pos.le,
    ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by positivity)] at e
  nlinarith

-- BEGIN READER spiral_stabilizer
theorem spiral_stabilizer (b : ℝ) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ E : Set ℂ, MeasurableSet E → spiral b ((c * ·) ⁻¹' E) = spiral b E) :
    c = 1 := by
  have unit := norm_rigid b hc h
  let E := {z : ℂ | point b (‖z‖ ^ 2 / 2) = z}
  have hm : MeasurableSet E :=
    measurableSet_eq_fun ((measurable_point b).comp ((measurable_norm.pow_const 2).div_const 2))
      measurable_id
  have hf (t : ℝ) (ht : 0 < t) : point b t ∈ E := by
    change point b (‖point b t‖ ^ 2 / 2) = _
    rw [radius_sq b ht, mul_div_cancel_left₀ _ (by norm_num)]
  have hpos : 0 < spiral b E := by
    rw [mass b hm]
    apply lt_of_lt_of_le _ (measure_mono (s := Ioc (0 : ℝ) 1) ?_)
    · rw [Real.volume_Ioc]
      simp
    · exact fun t ht => ⟨hf t ht.1, ht.1⟩
  by_contra hn
  have hempty : point b ⁻¹' ((c * ·) ⁻¹' E) ∩ Ioi 0 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro t ⟨ht, hp⟩
    change point b (‖c * point b t‖ ^ 2 / 2) = c * point b t at ht
    rw [norm_mul, unit, one_mul, radius_sq b hp, mul_div_cancel_left₀ _ (by norm_num)] at ht
    have nz : point b t ≠ 0 := by
      simp [point, motion, Complex.exp_ne_zero]
    exact hn (mul_right_cancel₀ nz (ht.symm.trans (one_mul _).symm))
  have mc : Measurable (c * ·) := measurable_const.mul measurable_id
  rw [← h E hm, mass b (mc hm),
    hempty, measure_empty] at hpos
  exact lt_irrefl _ hpos
-- END READER spiral_stabilizer

/-- Multiplier for the vector field obtained by a positive quarter turn. -/
def transverse (b s : ℝ) : ℂ :=
  Complex.exp (↑(s / 2) * (-↑b + Complex.I))

-- BEGIN READER transverse_obstruction
theorem transverse_obstruction (b : ℝ) :
    ∃ (s : ℝ) (E : Set ℂ), MeasurableSet E ∧
      spiral b ((transverse b s * ·) ⁻¹' E) ≠ spiral b E := by
  by_contra! h
  have fix (s : ℝ) := spiral_stabilizer b (c := transverse b s) (Complex.exp_ne_zero _) (h s)
  have e : b = 0 := by
    simpa [transverse, Complex.norm_exp] using congrArg norm (fix 2)
  have f := fix (2 * Real.pi)
  rw [transverse, e, mul_div_cancel_left₀ _ (by norm_num)] at f
  norm_num [Complex.exp_pi_mul_I] at f
-- END READER transverse_obstruction

end RicciFlow.Geometry.SurfaceMeasures
