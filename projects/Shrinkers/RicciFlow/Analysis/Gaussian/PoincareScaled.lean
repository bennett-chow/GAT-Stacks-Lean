/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.Poincare
import RicciFlow.Analysis.Gaussian.EuclideanDensity

/-! # Gaussian Poincare with its exact variance and volume density -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter InnerProductSpace Set
open scoped Topology RealInnerProductSpace NNReal ENNReal
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Poincare transported under a nonzero scalar dilation of the actual Gaussian. -/
theorem gaussian_variance_le_map_smul {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) {c : ℝ} (hc0 : c ≠ 0) :
    let μ := (stdGaussian E).map (fun x => c • x)
    variance w μ ≤ c ^ 2 * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ := by
  dsimp only
  have hd2 : Continuous (fun x => ‖fderiv ℝ w x‖ ^ 2) :=
    (hw.continuous_fderiv (by norm_num)).norm.pow 2
  rw [variance_map hw.continuous.measurable.aemeasurable (by fun_prop),
    integral_map (by fun_prop) hd2.aestronglyMeasurable]
  have hu : ContDiff ℝ 2 (fun x : E => w (c • x)) :=
    hw.comp (contDiff_id.const_smul c)
  have he := gaussian_variance_le_integral_fderiv_sq hu (hc.comp_smul hc0)
  have hd (x : E) : fderiv ℝ (fun y => w (c • y)) x = c • fderiv ℝ w (c • x) := by
    have h := ((hw.differentiable (by norm_num) (c • x)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).const_smul c)
    change fderiv ℝ (w ∘ (fun y : E => c • y)) x = _
    rw [h.fderiv]
    ext y
    simp
  simp_rw [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at he
  rw [integral_const_mul] at he
  exact he

/-- Sharp Poincare for the exact Euclidean Gaussian density of variance v. -/
theorem gaussian_variance_le_density {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => ENNReal.ofReal (euclideanGaussianDensity (v : ℝ) x))
    variance w μ ≤ (v : ℝ) * ∫ x, ‖gradient w x‖ ^ 2 ∂μ := by
  have hv0 : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have he := gaussian_variance_le_map_smul hw hc (Real.sqrt_pos.mpr hv0).ne'
  dsimp only at he ⊢
  rw [map_stdGaussian_sqrt_eq_withDensity v hv, Real.sq_sqrt v.coe_nonneg] at he
  simpa only [gradient, LinearIsometryEquiv.norm_map] using he

/-- Exact variance-2tau Gaussian Poincare, with its Euclidean volume density. -/
theorem gaussian_variance_le_two_tau {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 2 w)
    (hc : HasCompactSupport w) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun x => ENNReal.ofReal
        ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * τ))))
    variance w μ ≤ 2 * τ * ∫ x, ‖gradient w x‖ ^ 2 ∂μ := by
  let v : ℝ≥0 := ⟨2 * τ, by positivity⟩
  have hv : v ≠ 0 := by
    intro he
    have hz := congrArg (fun z : ℝ≥0 => (z : ℝ)) he
    change 2 * τ = 0 at hz
    linarith
  have he := gaussian_variance_le_density hv hw hc
  have hcoe : (v : ℝ) = 2 * τ := rfl
  dsimp only [euclideanGaussianDensity] at he
  rw [hcoe] at he
  have h1 : 2 * Real.pi * (2 * τ) = 4 * Real.pi * τ := by ring
  have h2 : 2 * (2 * τ) = 4 * τ := by ring
  simpa only [h1, h2] using he


end RicciFlow.Analysis.Gaussian
