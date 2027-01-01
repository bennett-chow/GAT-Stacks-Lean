import SpinCIndex.evidence.ProCompletedSpectralModesConsumer
import IndexTheory.SpinCIndex.KernelTraceIntegrability

/-! A convergent kernel between the original finite-dimensional fibers from
completed regularity modes. This construction does not claim smoothness.
The diagonal trace is integrated only after its integrability is proved. -/

noncomputable section
open ContinuousLinearMap MeasureTheory

namespace IndexTheory.SpinCIndex.ProCompletedKernelConsumer
open ProCompletedSpectralModesConsumer

variable {ι X H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {B : X → Type*} [∀ x, NormedAddCommGroup (B x)]
  [∀ x, InnerProductSpace ℂ (B x)] [∀ x, FiniteDimensional ℂ (B x)]

/-- The original two-fiber series evaluated on completed spectral modes. -/
def completedSpectralKernel (b : HilbertBasis ι ℂ H) (rate : ι → ℝ)
    (Q : H →L[ℂ] G) (p : ℕ) (ev : ∀ x, G →L[ℂ] B x)
    (t : ℝ) (x y : X) : B y →L[ℂ] B x :=
  spectralSectionKernel (fun j x => ev x (completedSpectralMode b rate Q p j)) rate t x y

/-- The actual completed-mode kernel series converges absolutely in
operator norm at every pair of original fibers, for each positive time. -/
theorem completedSpectralKernel_hasSum
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (Q : H →L[ℂ] G) (p : ℕ) (ev : ∀ x, G →L[ℂ] B x)
    (A : ℝ) (hA : 0 ≤ A) (hEval : ∀ x, ‖ev x‖ ≤ A)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (x y : X) :
    Summable (fun j => ‖Real.exp (-t * rate j) • InnerProductSpace.rankOne ℂ
      (ev x (completedSpectralMode b rate Q p j))
      (ev y (completedSpectralMode b rate Q p j))‖) ∧
    HasSum (fun j => Real.exp (-t * rate j) • InnerProductSpace.rankOne ℂ
      (ev x (completedSpectralMode b rate Q p j))
      (ev y (completedSpectralMode b rate Q p j)))
      (completedSpectralKernel b rate Q p ev t x y) := by
  let : ∀ x, CompleteSpace (B x) := fun x => FiniteDimensional.complete ℂ (B x)
  have hb := completedSpectralMode_evaluation_bound b rate hrate Q p ev A hEval
  have hC := mul_nonneg hA (norm_nonneg Q)
  exact ⟨summable_norm_spectralSectionKernel _ rate hrate (A * ‖Q‖) hC p hb ht hs x y,
    hasSum_spectralSectionKernel _ rate hrate (A * ‖Q‖) hC p hb ht hs x y⟩

variable [MeasurableSpace X]

/-- The diagonal trace of this same convergent fiber series is integrable
and integrates to its original heat-weight sum with complex fiber rank. -/
theorem completedSpectralKernel_integral_trace
    (μ : Measure X) [IsFiniteMeasure μ]
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j)
    (J : G →L[ℂ] H) (Q : H →L[ℂ] G) (p : ℕ) (hQ : J.comp Q = R ^ p)
    (ev : ∀ x, G →L[ℂ] B x)
    (hi : ∀ w, Integrable (fun x => ‖ev x w‖ ^ 2) μ)
    (hn : ∀ w, (∫ x, ‖ev x w‖ ^ 2 ∂μ) = ‖J w‖ ^ 2)
    (A : ℝ) (hA : 0 ≤ A) (hEval : ∀ x, ‖ev x‖ ≤ A)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j))) :
    Integrable (fun x => (LinearMap.trace ℂ (B x)
      (completedSpectralKernel b rate Q p ev t x x).toLinearMap).re) μ ∧
      (∫ x, (LinearMap.trace ℂ (B x)
        (completedSpectralKernel b rate Q p ev t x x).toLinearMap).re ∂μ) =
        ∑' j, Real.exp (-t * rate j) := by
  have hb := completedSpectralMode_evaluation_bound b rate hrate Q p ev A hEval
  have hm := completedSpectralMode_integral_norm μ b rate hrate R hR J Q p hQ ev hi hn
  have hC := mul_nonneg hA (norm_nonneg Q)
  exact ⟨integrable_re_trace_spectralSectionKernel μ _ rate hrate (A * ‖Q‖) hC p
      hb (fun j => (hm j).1) ht hs,
    integral_re_trace_spectralSectionKernel μ _ rate hrate (A * ‖Q‖) hC p hb
      (fun j => (hm j).1) (fun j => (hm j).2) ht hs⟩

#check @completedSpectralKernel
#print axioms completedSpectralKernel
#print completedSpectralKernel
#check @completedSpectralKernel_hasSum
#print axioms completedSpectralKernel_hasSum
#check @completedSpectralKernel_integral_trace
#print axioms completedSpectralKernel_integral_trace

end IndexTheory.SpinCIndex.ProCompletedKernelConsumer
