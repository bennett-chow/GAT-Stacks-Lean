/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Weighted Euler averages and primitives

The real parameter may have either sign. The weight is evaluated only on the
nonnegative integration interval, so no negative-base convention is used.
-/

noncomputable section
open MeasureTheory
open scoped Topology

namespace EulerIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weighted average along the segment from the origin to `s`. -/
def average (l : ℝ) (F : ℝ → E) (s : ℝ) : E :=
  ∫ t in (0 : ℝ)..1, t ^ l • F (s * t)

/-- The weighted primitive with its canonical value zero at the origin. -/
def primitive (l : ℝ) (F : ℝ → E) (s : ℝ) : E := s • average l F s

/-- Exact mass of the weight, valid including exponent zero. -/
theorem average_const [CompleteSpace E] {l : ℝ} (hl : 0 ≤ l) (c : E) (s : ℝ) :
    average l (fun _ => c) s = (l + 1)⁻¹ • c := by
  rw [average, intervalIntegral.integral_smul_const,
    integral_rpow (Or.inl (by linarith : -1 < l))]
  simp [Real.zero_rpow (by linarith : l + 1 ≠ 0), one_div]

/-- The average at the origin is the zeroth weighted moment. -/
theorem average_zero [CompleteSpace E] {l : ℝ} (hl : 0 ≤ l) (F : ℝ → E) :
    average l F 0 = (l + 1)⁻¹ • F 0 := by
  simpa only [average, zero_mul] using average_const hl (F 0) 0

/-- The primitive is filled by zero, with no assumption on the input. -/
theorem primitive_zero (l : ℝ) (F : ℝ → E) : primitive l F 0 = 0 := by
  simp [primitive]

/-- Continuous inputs have continuous weighted averages. -/
theorem continuous_average {l : ℝ} (hl : 0 ≤ l) {F : ℝ → E}
    (hF : Continuous F) : Continuous (average l F) := by
  have h : Continuous (fun p : ℝ × ℝ => p.2 ^ l • F (p.1 * p.2)) :=
    ((Real.continuous_rpow_const hl).comp continuous_snd).smul
      (hF.comp (continuous_fst.mul continuous_snd))
  have hi := continuous_parametric_integral_of_continuous (μ := volume) (f := fun s t =>
    t ^ l • F (s * t)) h (s := Set.Icc (0 : ℝ) 1) isCompact_Icc
  change Continuous (fun s => ∫ t in (0 : ℝ)..1, t ^ l • F (s * t))
  simpa only [integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one] using hi

/-- The weighted primitive is continuous through the origin. -/
theorem continuous_primitive {l : ℝ} (hl : 0 ≤ l) {F : ℝ → E}
    (hF : Continuous F) : Continuous (primitive l F) :=
  continuous_id.smul (continuous_average hl hF)

/-- A pointwise bound along the segment gives the exact weighted average bound. -/
theorem norm_average_le {l s M : ℝ} (hl : 0 ≤ l) {F : ℝ → E}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F (s * t)‖ ≤ M) :
    ‖average l F s‖ ≤ M / (l + 1) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ l * M) volume 0 1 :=
    ((Real.continuous_rpow_const hl).mul continuous_const).intervalIntegrable _ _
  have hb : ∀ᵐ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → ‖t ^ l • F (s * t)‖ ≤ t ^ l * M := by
    filter_upwards [] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul_of_nonneg_left (hF t ⟨ht.1.le, ht.2⟩) (Real.rpow_nonneg ht.1.le _)
  have h := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hb hi
  rw [intervalIntegral.integral_mul_const,
    integral_rpow (Or.inl (by linarith : -1 < l))] at h
  simpa only [Real.one_rpow, Real.zero_rpow (by linarith : l + 1 ≠ 0), sub_zero,
    one_div, inv_mul_eq_div, average] using h

/-- The primitive gains one factor of distance from the origin. -/
theorem norm_primitive_le {l s M : ℝ} (hl : 0 ≤ l) {F : ℝ → E}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F (s * t)‖ ≤ M) :
    ‖primitive l F s‖ ≤ |s| * (M / (l + 1)) := by
  rw [primitive, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_average_le hl hF) (abs_nonneg s)

/-- The signed change of variables retains the orientation when `s < 0`. -/
theorem abs_rpow_smul_primitive (l : ℝ) (F : ℝ → E) (s : ℝ) :
    |s| ^ l • primitive l F s = ∫ t in (0 : ℝ)..s, |t| ^ l • F t := by
  rw [primitive, smul_comm, average, ← intervalIntegral.integral_smul]
  have he : (∫ t in (0 : ℝ)..1, |s| ^ l • t ^ l • F (s * t)) =
      ∫ t in (0 : ℝ)..1, |s * t| ^ l • F (s * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa only [Set.uIcc_of_le zero_le_one] using ht
    simp only [smul_smul, abs_mul, abs_of_nonneg ht'.1,
      Real.mul_rpow (abs_nonneg s) ht'.1]
  rw [he]
  simpa only [mul_zero, mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun t => |t| ^ l • F t) s

/-- Integrating-factor representation away from the singular origin. -/
theorem primitive_eq_abs_rpow_integral (l : ℝ) (F : ℝ → E)
    {s : ℝ} (hs : s ≠ 0) :
    primitive l F s = |s| ^ (-l) • ∫ t in (0 : ℝ)..s, |t| ^ l • F t := by
  rw [← abs_rpow_smul_primitive l, smul_smul, ← Real.rpow_add (abs_pos.mpr hs)]
  simp

end EulerIntegral
