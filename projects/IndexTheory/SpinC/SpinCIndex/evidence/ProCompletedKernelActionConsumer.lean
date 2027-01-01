import SpinCIndex.evidence.ProCompletedKernelConsumer
import SpinCIndex.evidence.ProCompletedInnerProductConsumer

/-! The completed-mode fiber kernel acts as the original lifted heat.
Polarization supplies the original L2 Fourier coefficients. No smooth
representatives or independent kernel-operator identity are assumed. -/

noncomputable section
open ContinuousLinearMap MeasureTheory

namespace IndexTheory.SpinCIndex.ProCompletedKernelActionConsumer
open ProCompletedSpectralModesConsumer ProCompletedKernelConsumer

variable {ι X H G : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {B : X → Type*} [∀ x, NormedAddCommGroup (B x)]
  [∀ x, InnerProductSpace ℂ (B x)] [∀ x, FiniteDimensional ℂ (B x)]

/-- On every original completed regularity vector, the convergent two-fiber
kernel integrates to the same point evaluation of the lifted heat. -/
theorem completedSpectralKernel_integral_action
    (μ : Measure X) [IsFiniteMeasure μ]
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    (J : G →L[ℂ] H) (hJ : Function.Injective J)
    (Q : H →L[ℂ] G) (p : ℕ) (hQ : J.comp Q = R ^ p)
    (ev : ∀ x, G →L[ℂ] B x)
    (hi : ∀ w, Integrable (fun x => ‖ev x w‖ ^ 2) μ)
    (hn : ∀ w, (∫ x, ‖ev x w‖ ^ 2 ∂μ) = ‖J w‖ ^ 2)
    (A : ℝ) (hA : 0 ≤ A) (hEval : ∀ x, ‖ev x‖ ≤ A)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (v : G) (x : X) :
    Integrable (fun y => completedSpectralKernel b rate Q p ev t x y (ev y v)) μ ∧
      ev x (resolventHeatLift b rate hrate Q p t ht (J v)) =
        ∫ y, completedSpectralKernel b rate Q p ev t x y (ev y v) ∂μ := by
  let : ∀ x, CompleteSpace (B x) := fun x => FiniteDimensional.complete ℂ (B x)
  have hmeas : AEStronglyMeasurable (fun y => ‖ev y v‖) μ := by
    have h := Real.continuous_sqrt.comp_aestronglyMeasurable (hi v).aestronglyMeasurable
    simpa only [Function.comp_apply, Real.sqrt_sq_eq_abs, abs_norm] using h
  have hv : Integrable (fun y => ‖ev y v‖) μ := by
    apply Integrable.of_bound hmeas (A * ‖v‖)
    apply ae_of_all
    intro y
    simpa only [norm_norm] using (ev y).le_of_opNorm_le (hEval y) v
  have hpair := ProCompletedInnerProductConsumer.integral_inner_of_completed_norm μ J ev hi hn
  have hmode := completedSpectralMode_inclusion b rate hrate R hR J Q p hQ
  have hb := completedSpectralMode_evaluation_bound b rate hrate Q p ev A hEval
  have hint := integrable_and_integral_spectralSectionKernel_apply μ
    (fun j y => ev y (completedSpectralMode b rate Q p j)) rate hrate
    (A * ‖Q‖) (mul_nonneg hA (norm_nonneg Q)) p hb ht hs
    (fun y => ev y v) hv (fun j => (hpair (completedSpectralMode b rate Q p j) v).1) x
  have hsum := evaluate_resolventHeatLift_hasSum b rate hrate R hR J hJ Q p hQ
    (completedSpectralMode b rate Q p) hmode (ev x) t ht (J v)
  simp only [completedSpectralKernel]
  refine ⟨hint.1, ?_⟩
  rw [hint.2, ← hsum.tsum_eq]
  apply tsum_congr
  intro j
  rw [(hpair (completedSpectralMode b rate Q p j) v).2, hmode j, b.repr_apply_apply]

#check @completedSpectralKernel_integral_action
#print axioms completedSpectralKernel_integral_action

end IndexTheory.SpinCIndex.ProCompletedKernelActionConsumer
