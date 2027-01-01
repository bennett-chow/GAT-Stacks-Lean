import Continuation.DiracHeatKernel.HeatSeries
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Absolute convergence of the actual source-pairing heat coefficients in a regularity norm. -/
noncomputable section
namespace IndexTheory.SpinCIndex
variable {ι F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Polynomial bounds for the original source values and original regularity modes,
together with half-time heat summability, imply absolute convergence in the regularity norm. -/
theorem summable_norm_heat_inner_modes
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (source : ι → F) (mode : ι → W) (v : F)
    (A B : ℝ) (hA : 0 ≤ A) (p q : ℕ)
    (ha : ∀ j, ‖source j‖ ≤ A * (rate j + 1) ^ p)
    (hb : ∀ j, ‖mode j‖ ≤ B * (rate j + 1) ^ q)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun j => Real.exp (-(t / 2) * rate j))) :
    Summable (fun j => ‖((Real.exp (-rate j * t) : ℂ) * inner ℂ (source j) v) • mode j‖) := by
  have hm := (Real.summable_one_add_pow_heat_of_halfTime rate hrate ht hs (p + q)).mul_left
    (A * B * ‖v‖)
  apply Summable.of_nonneg_of_le (fun j => norm_nonneg _) _ hm
  intro j
  have hj : 0 ≤ rate j + 1 := add_nonneg (hrate j) zero_le_one
  have hc : ‖inner ℂ (source j) v‖ * ‖mode j‖ ≤
      (A * B * ‖v‖) * (rate j + 1) ^ (p + q) := by
    calc
      _ ≤ (‖source j‖ * ‖v‖) * ‖mode j‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ ≤ (A * (rate j + 1) ^ p * ‖v‖) * (B * (rate j + 1) ^ q) := by
        gcongr
        · exact ha j
        · exact hb j
      _ = _ := by rw [pow_add]; ring
  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ = Real.exp (-t * rate j) * (‖inner ℂ (source j) v‖ * ‖mode j‖) := by
      rw [show -rate j * t = -t * rate j by ring]
      ring
    _ ≤ Real.exp (-t * rate j) * ((A * B * ‖v‖) * (rate j + 1) ^ (p + q)) :=
      mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    _ = _ := by ring
end IndexTheory.SpinCIndex
