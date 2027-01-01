import Continuation.DiracHeatKernelTrace.FiberKernelTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integrated complex fiber trace of a spectral section kernel

Normalized original L² sections give the analytic heat trace after integration
of the actual diagonal fiber kernel. The measure, pointwise section norms and
normalization are retained explicitly; geometric producers supply these data.
-/

noncomputable section

open MeasureTheory

namespace IndexTheory.SpinCIndex

variable {ι X : Type*} [MeasurableSpace X] {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, FiniteDimensional ℂ (E x)]

/-- Integration of the original diagonal complex trace equals the sum of heat
weights, when the original sections have L² norm one for the same measure. -/
theorem integral_re_trace_spectralSectionKernel
    (μ : Measure X) (ψ : ι → ∀ x, E x) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    (hi : ∀ j, Integrable (fun x => ‖ψ j x‖ ^ 2) μ)
    (hn : ∀ j, ∫ x, ‖ψ j x‖ ^ 2 ∂μ = 1)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j))) :
    (∫ x, (LinearMap.trace ℂ (E x)
      (spectralSectionKernel ψ rate t x x).toLinearMap).re ∂μ) =
      ∑' j, Real.exp (-t * rate j) := by
  have : Countable ι := Set.countable_univ_iff.mp (by
    simpa only [Function.support, Real.exp_ne_zero, ne_eq, not_false_eq_true, Set.ofPred_true]
      using hs.countable_support)
  let F (j : ι) (x : X) : ℝ := Real.exp (-t * rate j) * ‖ψ j x‖ ^ 2
  have hF (j : ι) : Integrable (F j) μ := (hi j).const_mul _
  have hFi (j : ι) : ∫ x, F j x ∂μ = Real.exp (-t * rate j) := by
    simp only [F, integral_const_mul, hn j, mul_one]
  have hFn (j : ι) : ∫ x, ‖F j x‖ ∂μ = Real.exp (-t * rate j) := by
    rw [show (fun x => ‖F j x‖) = F j from funext (fun x =>
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))]
    exact hFi j
  have hw : Summable (fun j => Real.exp (-t * rate j)) := by
    simpa only [pow_zero, one_mul] using
      Real.summable_one_add_pow_heat_of_halfTime rate hrate ht hs 0
  have hsum := hasSum_integral_of_summable_integral_norm hF (by simpa only [hFn] using hw)
  have hpoint (x : X) : ∑' j, F j x =
      (LinearMap.trace ℂ (E x) (spectralSectionKernel ψ rate t x x).toLinearMap).re := by
    have hh := (spectralSectionKernel_trace_hasSum ψ rate hrate C hC m hψ ht hs x).mapL
      Complex.reCLM
    simpa only [Complex.reCLM_apply, Complex.ofReal_re, F] using hh.tsum_eq
  rw [← integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  symm
  simpa only [hFi] using hsum.tsum_eq

end IndexTheory.SpinCIndex
