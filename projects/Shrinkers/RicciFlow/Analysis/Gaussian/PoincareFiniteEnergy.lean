/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.PoincareExtension
import RicciFlow.Analysis.Gaussian.PoincareScaled

/-! # Gaussian Poincare for smooth finite-energy functions -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Variance-one Gaussian Poincare for C2 functions with finite value and gradient energy. -/
theorem gaussian_variance_le_integral_fderiv_sq_of_memLp {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hL : MemLp f 2 (stdGaussian E))
    (hE : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) (stdGaussian E)) :
    variance f (stdGaussian E) ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
  have hp (w : E → ℝ) (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) :
      variance w (stdGaussian E) ≤ 1 * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂stdGaussian E := by
    simpa only [one_mul] using gaussian_variance_le_integral_fderiv_sq hw hc
  simpa only [one_mul] using
    variance_le_integral_fderiv_sq_of_compact_test (stdGaussian E) hp hf hL hE

/-- The finite-energy inequality for an actual nonzero scalar dilation of the Gaussian. -/
theorem gaussian_variance_le_map_smul_of_memLp {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {c : ℝ} (hc : c ≠ 0)
    (hL : MemLp f 2 ((stdGaussian E).map (fun x => c • x)))
    (hE : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2)
      ((stdGaussian E).map (fun x => c • x))) :
    let μ := (stdGaussian E).map (fun x => c • x)
    variance f μ ≤ c ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  exact variance_le_integral_fderiv_sq_of_compact_test _
    (fun _ hw hcomp => gaussian_variance_le_map_smul hw hcomp hc) hf hL hE

/-- Finite-energy Poincare for the exact Euclidean variance-v Gaussian density. -/
theorem gaussian_variance_le_density_of_memLp {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hL : MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => ENNReal.ofReal (euclideanGaussianDensity (v : ℝ) x))))
    (hE : Integrable (fun x => ‖gradient f x‖ ^ 2)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
        (fun x => ENNReal.ofReal (euclideanGaussianDensity (v : ℝ) x)))) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => ENNReal.ofReal (euclideanGaussianDensity (v : ℝ) x))
    variance f μ ≤ (v : ℝ) * ∫ x, ‖gradient f x‖ ^ 2 ∂μ := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
    (fun x => ENNReal.ofReal (euclideanGaussianDensity (v : ℝ) x))
  have hμ : μ = (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun x => Real.sqrt (v : ℝ) • x) := (map_stdGaussian_sqrt_eq_withDensity v hv).symm
  let : IsProbabilityMeasure μ := hμ ▸ inferInstance
  have hbound (w : EuclideanSpace ℝ (Fin n) → ℝ)
      (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) :
      variance w μ ≤ (v : ℝ) * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ := by
    simpa only [gradient, LinearIsometryEquiv.norm_map] using gaussian_variance_le_density hv hw hc
  simpa only [gradient, LinearIsometryEquiv.norm_map] using
    variance_le_integral_fderiv_sq_of_compact_test μ hbound hf hL
      (by simpa only [gradient, LinearIsometryEquiv.norm_map] using hE)

/-- The exact variance-2tau inequality for C2 finite-energy tests, without support bounds. -/
theorem gaussian_variance_le_two_tau_of_memLp {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hL : MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => ENNReal.ofReal
        ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * τ))))))
    (hE : Integrable (fun x => ‖gradient f x‖ ^ 2)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
        (fun x => ENNReal.ofReal
          ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * τ)))))) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => ENNReal.ofReal
        ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * τ))))
    variance f μ ≤ 2 * τ * ∫ x, ‖gradient f x‖ ^ 2 ∂μ := by
  let v : ℝ≥0 := ⟨2 * τ, by positivity⟩
  have hv : v ≠ 0 := by
    intro he
    have hz := congrArg (fun z : ℝ≥0 => (z : ℝ)) he
    change 2 * τ = 0 at hz
    linarith
  have he := gaussian_variance_le_density_of_memLp (n := n) hv hf
  have hcoe : (v : ℝ) = 2 * τ := rfl
  dsimp only [euclideanGaussianDensity] at he
  rw [hcoe] at he
  have h1 : 2 * Real.pi * (2 * τ) = 4 * Real.pi * τ := by ring
  have h2 : 2 * (2 * τ) = 4 * τ := by ring
  rw [h1, h2] at he
  exact he hL hE

end RicciFlow.Analysis.Gaussian
