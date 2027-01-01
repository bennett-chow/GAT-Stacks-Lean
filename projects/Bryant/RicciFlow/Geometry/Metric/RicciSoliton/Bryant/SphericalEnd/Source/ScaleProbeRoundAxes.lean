/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeRoundTime
import Mathlib.Probability.Moments.Variance

/-! # The Gaussian axial term of the actual cylindrical distance observation

The axial coordinates of independent draws from the conjugate probability
are independent centered Gaussians. This computes their expected squared
difference under the actual cylindrical product measure.
-/
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace BryantBlueprint.SphericalEnd
noncomputable section

/-- Twice the variance is the mean squared difference of two independent
real Gaussian samples of the same law. -/
theorem gaussian_pair_sqDifference (v : ℝ≥0) :
    (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂(gaussianReal 0 v).prod (gaussianReal 0 v)) =
      2 * (v : ℝ) := by
  let G := gaussianReal 0 v
  have hi : Integrable (fun x : ℝ => x) G := (memLp_id_gaussianReal 1).integrable (by simp)
  have hs : Integrable (fun x : ℝ => x ^ 2) G :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hm : (∫ x : ℝ, x ∂G) = 0 := integral_id_gaussianReal
  have hvar : (∫ x : ℝ, x ^ 2 ∂G) = v := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa only [integral_id_gaussianReal, sub_zero] using h
  have hprod := (hi.mul_prod hi).const_mul (2 : ℝ)
  have hsum : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) (G.prod G) :=
    (hs.comp_fst G).add (hs.comp_snd G)
  change (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂G.prod G) = _
  rw [show (fun z : ℝ × ℝ => (z.1 - z.2)^2) =
      (fun z => (z.1^2 + z.2^2) - 2 * (z.1 * z.2)) by ext z; ring,
    integral_sub hsum hprod,
    integral_add (hs.comp_fst G) (hs.comp_snd G), integral_const_mul,
    integral_fun_fst (fun x : ℝ => x ^ 2), integral_fun_snd (fun x : ℝ => x ^ 2),
    integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x)]
  simp [hm, hvar, two_mul]

/-- Exact Gaussian contribution to the squared distance of two independently
sampled points on the measured shrinking three-cylinder. -/
theorem cylinderConjugate_axial_sqDifference (t : Iio (0 : ℝ)) :
    (∫ z : RoundCylinder × RoundCylinder, (z.1.2 - z.2.2) ^ 2
      ∂(cylinderConjugate t).prod (cylinderConjugate t)) = -4 * (t : ℝ) := by
  let μ := cylinderConjugate t
  let v := Real.toNNReal (-2 * (t : ℝ))
  have hm : μ.map Prod.snd = gaussianReal 0 v := by
    change (cylinderConjugate t).snd = _
    unfold cylinderConjugate
    let area := (volume : Measure (Euc 4)).toSphere
    let : NeZero area := ⟨Measure.toSphere_ne_zero _⟩
    exact Measure.snd_prod
  have hp := Measure.map_prod_map μ μ (f := Prod.snd) (g := Prod.snd)
    measurable_snd measurable_snd
  rw [hm] at hp
  have hh := gaussian_pair_sqDifference v
  rw [hp, integral_map (measurable_snd.prodMap measurable_snd).aemeasurable
    (show AEStronglyMeasurable (fun z : ℝ × ℝ => (z.1 - z.2)^2) _ by fun_prop)] at hh
  apply hh.trans
  have hnon : 0 ≤ -2 * (t : ℝ) := by linarith [show (t : ℝ) < 0 from t.2]
  rw [show (v : ℝ) = -2 * (t : ℝ) from Real.coe_toNNReal _ hnon]
  ring

end
end BryantBlueprint.SphericalEnd
