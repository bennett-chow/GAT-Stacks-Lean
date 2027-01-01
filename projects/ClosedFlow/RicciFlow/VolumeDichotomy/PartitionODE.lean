/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Analysis
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Integrating the partition differential inequality

Source: `VolumeDichotomy02.tex`, `eq:partition` and the ODE argument immediately
following `eq:LWmoment`. The real-variable integration is proved here. The
partition identity, calibration and scalar moment estimate remain explicit
producer obligations; no geometric producer is asserted in this module.
-/

noncomputable section
open Set MeasureTheory
namespace RicciFlow.VolumeDichotomy

/-- Integration of a power-saving differential error on a positive ray.
The corrected quotient is antitone, giving a uniform, explicit linear bound. -/
theorem linear_bound_of_partition_differential_inequality
    (Z d : ℝ → ℝ) {a A η : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hη : 0 < η)
    (hd : ∀ t, a ≤ t → HasDerivAt Z (d t) t)
    (herror : ∀ t, a ≤ t → t * d t - Z t ≤ A * t ^ (1 - η)) :
    ∀ t, a ≤ t → Z t ≤ (Z a / a + A / η * a ^ (-η)) * t := by
  let q : ℝ → ℝ := fun t => Z t / t + A / η * t ^ (-η)
  let q' : ℝ → ℝ := fun t => (d t * t - Z t) / t ^ 2 - A * t ^ (-η - 1)
  have hq : ∀ t, a ≤ t → HasDerivAt q (q' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha ht)
    convert ((hd t ht).div (hasDerivAt_id t) ht0).add
      ((Real.hasDerivAt_rpow_const (p := -η) (Or.inl ht0)).const_mul (A / η)) using 1
    · rfl
    · dsimp [q']
      simp only [mul_one]
      field_simp [ne_of_gt hη]
      ring
  have hq_nonpos : ∀ t, a ≤ t → q' t ≤ 0 := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht
    have hpower : t ^ (1 - η) = t ^ 2 * t ^ (-η - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add htpos]
      congr 1
      ring
    have he := herror t ht
    rw [hpower] at he
    dsimp [q']
    apply sub_nonpos.mpr
    apply (div_le_iff₀ (sq_pos_of_pos htpos)).mpr
    nlinarith
  have hanti : AntitoneOn q (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · intro t ht
      exact (hq t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hq t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hq t (interior_subset ht)).deriv]
      exact hq_nonpos t (interior_subset ht)
  intro t ht
  have hcomp := hanti (show a ∈ Ici a by simp) ht ht
  have hcorrection : 0 ≤ A / η * t ^ (-η) :=
    mul_nonneg (div_nonneg hA hη.le) (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le ha ht)) _)
  dsimp [q] at hcomp
  have hquot : Z t / t ≤ Z a / a + A / η * a ^ (-η) := by linarith
  exact (div_le_iff₀ (lt_of_lt_of_le ha ht)).mp hquot

/-- The scalar remainder appearing on the right of the exact partition identity. -/
def partitionScalarError {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f S F : X → ℝ) (T : ℝ) : ℝ :=
  ∫ x, (((2 * S x - 1) * T⁻¹ - T⁻¹ ^ 2 * S x) * F x) *
    gaussianWeight f T x ∂μ

/-- Calibration and a scalar remainder of lower order imply the differential
inequality used in the manuscript. The scalar exponent can be absorbed after
shrinking the calibration saving so that ε ≤ 1-η. -/
theorem partition_differential_inequality_of_errors
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f S F : X → ℝ)
    {a C₁ C₂ η ε : ℝ} (stage : PartitionStage μ f S F a)
    (ha : 4 ≤ a) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hε : ε ≤ 1 - η)
    (hcal : ∀ t, a ≤ t → transposePairing μ f S F t ≤ C₁ * t ^ (1 - η))
    (hscalar : ∀ t, a ≤ t → partitionScalarError μ f S F t ≤ C₂ * t ^ ε)
    {t : ℝ} (ht : a ≤ t) :
    t * stage.derivative t - partitionFunction μ f F t ≤
      (2 * (C₁ + C₂)) * t ^ (1 - η) := by
  have ht4 : 4 ≤ t := ha.trans ht
  have htpos : 0 < t := by linarith
  have hinv : t⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using
      (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ t))
  have hfactor : 1 / 2 ≤ 1 - t⁻¹ := by linarith
  have hp : 0 ≤ t ^ (1 - η) := Real.rpow_nonneg htpos.le _
  have herr : partitionScalarError μ f S F t ≤ C₂ * t ^ (1 - η) :=
    (hscalar t ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hε) hC₂)
  have hid := stage.identity t ht
  change (1 - t⁻¹) * (t * stage.derivative t - partitionFunction μ f F t) =
    transposePairing μ f S F t + partitionScalarError μ f S F t at hid
  have hcal' := hcal t ht
  have hsum : 0 ≤ (C₁ + C₂) * t ^ (1 - η) := mul_nonneg (add_nonneg hC₁ hC₂) hp
  by_cases hnonpos : t * stage.derivative t - partitionFunction μ f F t ≤ 0
  · nlinarith
  · have hmul := mul_le_mul_of_nonneg_right hfactor (le_of_not_ge hnonpos)
    nlinarith

/-- The partition identity plus the two error estimates gives `Z(T) ≤ C T`
on the whole large ray, with one positive constant independent of T. -/
theorem partitionFunction_linear_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f S F : X → ℝ)
    {a C₁ C₂ η ε : ℝ} (stage : PartitionStage μ f S F a)
    (ha : 4 ≤ a) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hη : 0 < η)
    (hε : ε ≤ 1 - η)
    (hcal : ∀ t, a ≤ t → transposePairing μ f S F t ≤ C₁ * t ^ (1 - η))
    (hscalar : ∀ t, a ≤ t → partitionScalarError μ f S F t ≤ C₂ * t ^ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, a ≤ t → partitionFunction μ f F t ≤ C * t := by
  let C := partitionFunction μ f F a / a + (2 * (C₁ + C₂)) / η * a ^ (-η)
  have hb := linear_bound_of_partition_differential_inequality
    (partitionFunction μ f F) stage.derivative (by linarith : 0 < a)
    (by positivity : 0 ≤ 2 * (C₁ + C₂)) hη stage.hasDeriv
    (fun t ht => partition_differential_inequality_of_errors μ f S F stage
      ha hC₁ hC₂ hε hcal hscalar ht)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro t ht
  exact (hb t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith))

end RicciFlow.VolumeDichotomy
