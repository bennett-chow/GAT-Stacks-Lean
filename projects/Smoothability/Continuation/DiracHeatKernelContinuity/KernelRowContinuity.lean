import Continuation.DiracHeatKernelAction.KernelAction
import Continuation.DiracHeatKernelContinuity.HeatSeriesContinuity

/-!
# Continuity of an original kernel row applied to an actual section

The target is the fixed output fiber. The input fiber may vary, and only its
actual Hermitian pairings with the original eigensections are used. This is the
continuity needed for a Banach-valued Gaussian initial-column limit.
-/

noncomputable section

namespace IndexTheory.SpinCIndex

variable {ι X : Type*} {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]

/-- The coefficients of a kernel row applied to a bounded section retain an
explicit polynomial bound in the original output-fiber norm. -/
theorem norm_kernelRow_coefficient_le
    (ψ : ι → ∀ x, E x) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    (u : ∀ x, E x) (B : ℝ) (hB : 0 ≤ B) (hu : ∀ x, ‖u x‖ ≤ B)
    (j : ι) (x y : X) :
    ‖inner ℂ (ψ j y) (u y) • ψ j x‖ ≤ C ^ 2 * B * (rate j + 1) ^ (m + m) := by
  rw [norm_smul]
  have hp : 0 ≤ C * (rate j + 1) ^ m :=
    mul_nonneg hC (pow_nonneg (by linarith [hrate j]) _)
  calc
    _ ≤ (‖ψ j y‖ * ‖u y‖) * ‖ψ j x‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ ≤ ((C * (rate j + 1) ^ m) * B) * (C * (rate j + 1) ^ m) :=
      mul_le_mul (mul_le_mul (hψ j y) (hu y) (norm_nonneg _) hp) (hψ j x)
        (norm_nonneg _) (mul_nonneg hp hB)
    _ = _ := by rw [pow_add]; ring

variable [∀ x, CompleteSpace (E x)] [TopologicalSpace X]

/-- Every positive-time kernel row acts continuously on a bounded section
whose actual Hermitian pairings with the eigensections are continuous. -/
theorem continuous_spectralSectionKernel_apply
    (ψ : ι → ∀ x, E x) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    (u : ∀ x, E x) (B : ℝ) (hB : 0 ≤ B) (hu : ∀ x, ‖u x‖ ≤ B)
    (hi : ∀ j, Continuous (fun y => inner ℂ (ψ j y) (u y)))
    {t : ℝ} (ht : 0 < t)
    (hsum : Summable (fun j => Real.exp (-(t / 2) * rate j))) (x : X) :
    Continuous (fun y => spectralSectionKernel ψ rate t x y (u y)) := by
  have he : (fun y => spectralSectionKernel ψ rate t x y (u y)) =
      (fun y => ∑' j, Real.exp (-t * rate j) • (inner ℂ (ψ j y) (u y) • ψ j x)) := by
    funext y
    exact (spectralSectionKernel_apply_hasSum ψ rate hrate C hC m hψ ht hsum u x y).tsum_eq.symm
  rw [he]
  apply continuousOn_univ.mp
  exact continuousOn_heatSeries rate hrate
    (fun j y => inner ℂ (ψ j y) (u y) • ψ j x) (fun _ => t) Set.univ
    (C ^ 2 * B) (mul_nonneg (sq_nonneg C) hB) (m + m)
    (fun j y _ => norm_kernelRow_coefficient_le ψ rate hrate C hC m hψ u B hB hu j x y)
    (fun j => ((hi j).smul continuous_const).continuousOn) continuousOn_const
    ht (fun _ _ => le_rfl) hsum

end IndexTheory.SpinCIndex
