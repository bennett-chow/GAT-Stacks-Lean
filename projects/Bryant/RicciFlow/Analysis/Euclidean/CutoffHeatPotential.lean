/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.CutoffNashLower

/-! # The localized sharp Euclidean inequality in heat-potential variables -/
noncomputable section
open Set MeasureTheory Function Real
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Euclidean
private abbrev E := EuclideanSpace ℝ (Fin 4)

/-- The square root of Perelman's normalized density in four dimensions at unit scale. -/
def unitHeatAmplitude (f : E → ℝ) (x : E) : ℝ := (4 * π)⁻¹ * exp (-f x / 2)

theorem unitHeatAmplitude_fderiv_energy (f : E → ℝ) {x : E} (hf : DifferentiableAt ℝ f x) :
    4 * ‖fderiv ℝ (unitHeatAmplitude f) x‖ ^ 2 =
      (unitHeatAmplitude f x) ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by
  let q (z : ℝ) := (4 * π)⁻¹ * exp (-z / 2)
  have hd : HasDerivAt q (-(q (f x)) / 2) (f x) := by
    convert ((((hasDerivAt_id (f x)).neg.div_const 2).exp).const_mul (4 * π)⁻¹) using 1
    all_goals dsimp [q]
    all_goals ring
  change 4 * ‖fderiv ℝ (q ∘ f) x‖ ^ 2 = (q (f x)) ^ 2 * ‖fderiv ℝ f x‖ ^ 2
  rw [(hd.comp_hasFDerivAt x hf.hasFDerivAt).fderiv]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The gradient, potential, cutoff and mass-deficit terms carry the exact unit-scale
four-dimensional Perelman normalization. All terms are Euclidean integrals in the chart. -/
theorem localized_perelman_potential_four (f χ : E → ℝ) (hf : ContDiff ℝ 2 f)
    (hχ : ContDiff ℝ 2 χ) (K : Set E) (hK : IsCompact K) (hs : tsupport χ ⊆ K)
    {δ : ℝ} (hδ : 0 < δ) :
    let w := fun x => (unitHeatAmplitude f x) ^ 2
    let m := ∫ x in K, (χ x) ^ 2 * w x
    0 ≤ (1 + δ) * (∫ x in K, (χ x) ^ 2 * w x * ‖fderiv ℝ f x‖ ^ 2) +
      4 * (1 + δ⁻¹) * (∫ x in K, w x * ‖fderiv ℝ χ x‖ ^ 2) +
      (∫ x in K, (χ x) ^ 2 * w x * (f x - 4)) + m * log m +
      (∫ x in K, (1 - (χ x) ^ 2) * w x) := by
  intro w m
  let u := unitHeatAmplitude f
  have hu : ContDiff ℝ 2 u := by
    change ContDiff ℝ 2 (fun x => (4 * π)⁻¹ * exp (-f x / 2))
    fun_prop
  have H := localized_sharp_logSobolev_four u χ hu hχ K hK hs hδ
  have hgrad : 4 * (∫ x in K, (χ x)^2 * ‖fderiv ℝ u x‖^2) =
      ∫ x in K, (χ x)^2 * w x * ‖fderiv ℝ f x‖^2 := by
    rw [← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ (fun x => ?_))
    dsimp only [w, u]
    linear_combination (χ x)^2 *
      unitHeatAmplitude_fderiv_energy f (hf.differentiable (by norm_num) x)
  let C := 2 * log (4 * π)
  have hpos : 0 < 4 * π := by positivity
  have hlog (x : E) : log (u x ^ 2) = -f x - C := by
    unfold u unitHeatAmplitude
    rw [log_pow, log_mul (inv_ne_zero hpos.ne') (exp_pos _).ne', log_inv, log_exp]
    dsimp only [C]
    ring
  have hw : Continuous w := hu.continuous.pow 2
  have hχw := (hχ.continuous.pow 2).mul hw
  have hI : IntegrableOn (fun x => (χ x)^2 * w x) K := hχw.continuousOn.integrableOn_compact hK
  have hmean : (∫ x in K, (χ x)^2 * ((u x)^2 * log ((u x)^2))) +
      (4 + C) * m = -(∫ x in K, (χ x)^2 * w x * (f x - 4)) := by
    rw [← integral_neg, show (4+C)*m =
      ∫ x in K, (4+C) * ((χ x)^2 * w x) from (integral_const_mul _ _).symm]
    have hi : IntegrableOn (fun x => (χ x)^2 * ((u x)^2 * log ((u x)^2))) K :=
      ((hχ.continuous.pow 2).mul
      (continuous_mul_log.comp (hu.continuous.pow 2))).continuousOn.integrableOn_compact hK
    rw [← integral_add hi (hI.const_mul _)]
    apply integral_congr_ae (ae_of_all _ (fun x => ?_))
    simp only [hlog]
    change (χ x)^2 * ((u x)^2 * (-f x - C)) + (4+C) * ((χ x)^2 * (u x)^2) =
      -((χ x)^2 * (u x)^2 * (f x-4))
    ring
  change 0 ≤ 4 * (1 + δ) * _ + _ - _ - (4 + C) * m + m * log m + _ at H
  rw [show 4*(1+δ) = (1+δ)*4 by ring, mul_assoc, hgrad] at H
  linarith only [H,hmean]
end RicciFlow.Analysis.Euclidean
