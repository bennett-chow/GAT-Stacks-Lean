import SpinCIndex.evidence.ProCompletedEvaluationSummabilityConsumer
import IndexTheory.SpinCIndex.RegularityKernelAction

/-! Actual completed regularity representatives of an original Hilbert
eigenbasis. Their pointwise values and norm laws require no smooth-vector
assumption. These are inputs to the existing spectral bundle-kernel series. -/

noncomputable section
open ContinuousLinearMap MeasureTheory

namespace IndexTheory.SpinCIndex.ProCompletedSpectralModesConsumer

variable {ι X H G : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {B : X → Type*} [∀ x, NormedAddCommGroup (B x)]
  [∀ x, InnerProductSpace ℂ (B x)]

/-- The original eigenmode lifted into the completed regularity space by
the same resolvent power, with its exact compensating scalar. -/
def completedSpectralMode (b : HilbertBasis ι ℂ H) (rate : ι → ℝ)
    (Q : H →L[ℂ] G) (p : ℕ) (j : ι) : G :=
  (((rate j + 1) ^ p : ℝ) : ℂ) • Q (b j)

/-- Its original Hilbert image is exactly the original unit basis vector. -/
theorem completedSpectralMode_inclusion
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    (J : G →L[ℂ] H) (Q : H →L[ℂ] G) (p : ℕ) (hQ : J.comp Q = R ^ p)
    (j : ι) : J (completedSpectralMode b rate Q p j) = b j := by
  rw [completedSpectralMode, map_smul,
    ProCompletedEvaluationSummabilityConsumer.inclusion_resolventPower_mode b rate R hR J Q p hQ j,
    smul_smul, Complex.ofReal_inv, mul_inv_cancel₀, one_smul]
  exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (ne_of_gt (by linarith [hrate j])))

omit [MeasurableSpace X] in
/-- Bounded evaluation yields a uniform polynomial bound for every actual
completed mode. The exponent is precisely the resolvent power. -/
theorem completedSpectralMode_evaluation_bound
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (Q : H →L[ℂ] G) (p : ℕ) (ev : ∀ x, G →L[ℂ] B x)
    (A : ℝ) (hEval : ∀ x, ‖ev x‖ ≤ A) (j : ι) (x : X) :
    ‖ev x (completedSpectralMode b rate Q p j)‖ ≤
      (A * ‖Q‖) * (rate j + 1) ^ p := by
  rw [completedSpectralMode, map_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [hrate j]) p)]
  have hb : ‖ev x (Q (b j))‖ ≤ A * ‖Q‖ := by
    calc
      _ ≤ ‖ev x‖ * ‖Q (b j)‖ := (ev x).le_opNorm _
      _ ≤ ‖ev x‖ * (‖Q‖ * ‖b j‖) :=
        mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _)
      _ = ‖ev x‖ * ‖Q‖ := by rw [b.orthonormal.norm_eq_one, mul_one]
      _ ≤ A * ‖Q‖ := mul_le_mul_of_nonneg_right (hEval x) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith [hrate j]) p)).trans_eq
    (mul_comm _ _)

/-- The completed integral norm identity normalizes these same modes,
including an explicit integrability conclusion. -/
theorem completedSpectralMode_integral_norm
    (μ : Measure X) (b : HilbertBasis ι ℂ H)
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    (J : G →L[ℂ] H) (Q : H →L[ℂ] G) (p : ℕ) (hQ : J.comp Q = R ^ p)
    (ev : ∀ x, G →L[ℂ] B x)
    (hi : ∀ w, Integrable (fun x => ‖ev x w‖ ^ 2) μ)
    (hn : ∀ w, (∫ x, ‖ev x w‖ ^ 2 ∂μ) = ‖J w‖ ^ 2) (j : ι) :
    Integrable (fun x => ‖ev x (completedSpectralMode b rate Q p j)‖ ^ 2) μ ∧
      (∫ x, ‖ev x (completedSpectralMode b rate Q p j)‖ ^ 2 ∂μ) = 1 := by
  refine ⟨hi _, ?_⟩
  rw [hn, completedSpectralMode_inclusion b rate hrate R hR J Q p hQ j,
    b.orthonormal.norm_eq_one, one_pow]

#check @completedSpectralMode
#print axioms completedSpectralMode
#print completedSpectralMode
#check @completedSpectralMode_inclusion
#print axioms completedSpectralMode_inclusion
#check @completedSpectralMode_evaluation_bound
#print axioms completedSpectralMode_evaluation_bound
#check @completedSpectralMode_integral_norm
#print axioms completedSpectralMode_integral_norm

end IndexTheory.SpinCIndex.ProCompletedSpectralModesConsumer
