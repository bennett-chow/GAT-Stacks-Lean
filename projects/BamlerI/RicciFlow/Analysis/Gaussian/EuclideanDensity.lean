/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.DensityTransport
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The exact volume density of an isotropic Euclidean Gaussian -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace RicciFlow.Analysis.Gaussian

/-- Centered isotropic variance-v Gaussian density relative to canonical
Euclidean volume. Applications assume v>0. -/
def euclideanGaussianDensity {n : ℕ} (v : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi * v) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * v))

private theorem inv_sqrt_pow (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (Real.sqrt a)⁻¹ ^ n = a ^ (-(n : ℝ) / 2) := by
  rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ha, ← Real.rpow_neg ha]
  congr 1
  ring

/-- The product of the actual real Gaussian probability densities is exactly
the rotationally invariant Euclidean density, with the dimension constant intact. -/
theorem prod_gaussianPDFReal_eq_euclideanGaussianDensity {n : ℕ} (v : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∏ i, gaussianPDFReal 0 v (x i)) = euclideanGaussianDensity (v : ℝ) x := by
  simp only [gaussianPDFReal, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  rw [inv_sqrt_pow _ (by positivity)]
  simp only [euclideanGaussianDensity, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- A finite product of actual real centered Gaussians transported to Euclidean
space has the exact stated volume density. Positive variance is explicit. -/
theorem map_pi_gaussian_eq_withDensity {n : ℕ} (v : ℝ≥0) (hv : v ≠ 0) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).map (WithLp.toLp 2) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
        (fun x => ENNReal.ofReal (euclideanGaussianDensity (v : ℝ) x)) := by
  have hpi : Measure.pi (fun _ : Fin n => gaussianReal 0 v) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ∏ i, ENNReal.ofReal (gaussianPDFReal 0 v (x i))) := by
    simp_rw [gaussianReal_of_var_ne_zero _ hv, gaussianPDF_def]
    exact RicciFlow.Analysis.Integration.Measure.pi_withDensity_ofReal
      (fun _ => gaussianPDFReal 0 v) (fun _ => measurable_gaussianPDFReal 0 v)
  rw [hpi]
  have he := RicciFlow.Analysis.Integration.Measure.map_withDensity_equiv
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume
    (f := fun x => ∏ i, ENNReal.ofReal (gaussianPDFReal 0 v (x i))) (by fun_prop)
  change ((volume : Measure (Fin n → ℝ)).withDensity
    (fun x => ∏ i, ENNReal.ofReal (gaussianPDFReal 0 v (x i)))).map
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)) = _
  have hvmap : (volume : Measure (Fin n → ℝ)).map
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)) = volume :=
    (PiLp.volume_preserving_toLp (Fin n)).map_eq
  rw [he, hvmap]
  congr 1
  funext x
  change (∏ i, ENNReal.ofReal (gaussianPDFReal 0 v (x i))) = _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 v (x i))]
  congr 1
  exact prod_gaussianPDFReal_eq_euclideanGaussianDensity v x


/-- Scaling the canonical standard Gaussian by sqrt(v) gives exactly the
Euclidean volume density with variance v. -/
theorem map_stdGaussian_sqrt_eq_withDensity {n : ℕ} (v : ℝ≥0) (hv : v ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x => Real.sqrt (v : ℝ) • x) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
        (fun x => ENNReal.ofReal (euclideanGaussianDensity (v : ℝ) x)) := by
  let c := Real.sqrt (v : ℝ)
  have hr : (gaussianReal 0 1).map (fun x => c * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [c, Real.sq_sqrt v.coe_nonneg]
  have hp : (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
      (fun x i => c * x i) = Measure.pi (fun _ : Fin n => gaussianReal 0 v) := by
    rw [Measure.pi_map_pi (fun _ =>
      (show Measurable (fun x : ℝ => c * x) by fun_prop).aemeasurable)]
    simp_rw [hr]
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
    (fun x => c • WithLp.toLp 2 x) = _
  have he : (fun x : Fin n → ℝ => c • WithLp.toLp 2 x) =
      (WithLp.toLp 2) ∘ (fun x i => c * x i) := by
    funext x
    rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), hp]
  exact map_pi_gaussian_eq_withDensity v hv

end RicciFlow.Analysis.Gaussian

