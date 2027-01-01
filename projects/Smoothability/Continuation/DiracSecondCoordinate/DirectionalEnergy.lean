import Continuation.SpinCCompatibility.Donor.HermitianSectionH1
import Smoothability.Analysis.LpTwoNormIntegral

/-! A unit-direction derivative bound from the actual integrated coordinate energy. -/
noncomputable section
open MeasureTheory
namespace Smoothability.DiracSecondCoordinate

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A unit-direction L2 derivative is controlled by the actual coordinate energy. -/
theorem directionalL2_norm_le_of_energy
    (f : EuclideanSpace ℝ (Fin n) → F) (v : EuclideanSpace ℝ (Fin n))
    (hv : ‖v‖ ≤ 1)
    (hf : MemLp f 2 volume) (hdf : MemLp (fderiv ℝ f) 2 volume)
    (hdv : MemLp (fun y => fderiv ℝ f y v) 2 volume)
    (C N : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (henergy : (∫ y, ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2) ≤ C * N ^ 2) :
    ‖hdv.toLp (fun y => fderiv ℝ f y v)‖ ≤ (1 + C) * N := by
  have hsq : ‖hdv.toLp (fun y => fderiv ℝ f y v)‖ ^ 2 ≤
      ∫ y, ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2 := by
    rw [MemLp.norm_toLp_sq_integral]
    apply integral_mono
      (hdv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      ((hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
        (hdf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)))
    intro y
    have he : ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ :=
      ((fderiv ℝ f y).le_opNorm v).trans
        (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hv (norm_nonneg (fderiv ℝ f y)))
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr he).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) hN)).mp
  have h := hsq.trans henergy
  nlinarith [mul_nonneg hC (sq_nonneg N), mul_nonneg (sq_nonneg C) (sq_nonneg N)]

end Smoothability.DiracSecondCoordinate
