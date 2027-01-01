import Continuation.DiracHeatKernelTrace.KernelTraceIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Integrability of the actual spectral fiber trace

The original squared section norms are integrable. Their actual convergent
trace series is measurable and uniformly bounded on the same finite measure
space, so its integrability is derived before taking differences of integrals.
-/

noncomputable section

open MeasureTheory

namespace IndexTheory.SpinCIndex

variable {ι X : Type*} [MeasurableSpace X] {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, FiniteDimensional ℂ (E x)]

/-- The same original diagonal complex trace is integrable; this is a separate
claim from its totalized integral having the expected numerical value. -/
theorem integrable_re_trace_spectralSectionKernel
    (μ : Measure X) [IsFiniteMeasure μ]
    (ψ : ι → ∀ x, E x) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    (hi : ∀ j, Integrable (fun x => ‖ψ j x‖ ^ 2) μ)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j))) :
    Integrable (fun x => (LinearMap.trace ℂ (E x)
      (spectralSectionKernel ψ rate t x x).toLinearMap).re) μ := by
  have : Countable ι := Set.countable_univ_iff.mp (by
    simpa only [Function.support, Real.exp_ne_zero, ne_eq, not_false_eq_true, Set.ofPred_true]
      using hs.countable_support)
  let f (j : ι) (x : X) : ℝ := Real.exp (-t * rate j) * ‖ψ j x‖ ^ 2
  let u (j : ι) : ℝ := C ^ 2 * ((rate j + 1) ^ (m + m) * Real.exp (-t * rate j))
  have hu : Summable u :=
    (Real.summable_one_add_pow_heat_of_halfTime rate hrate ht hs (m + m)).mul_left _
  have hbound (j : ι) (x : X) : ‖f j x‖ ≤ u j := by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    calc
      _ ≤ Real.exp (-t * rate j) * (C * (rate j + 1) ^ m) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hψ j x) 2)
          (Real.exp_pos _).le
      _ = _ := by dsimp [u]; rw [pow_add]; ring
  have hpoint (x : X) : ∑' j, f j x =
      (LinearMap.trace ℂ (E x) (spectralSectionKernel ψ rate t x x).toLinearMap).re := by
    have hh := (spectralSectionKernel_trace_hasSum ψ rate hrate C hC m hψ ht hs x).mapL
      Complex.reCLM
    simpa only [Complex.reCLM_apply, Complex.ofReal_re, f] using hh.tsum_eq
  have hmeas : AEStronglyMeasurable (fun x => ∑' j, f j x) μ :=
    (AEMeasurable.tsum (fun j => ((hi j).const_mul _).aemeasurable)).aestronglyMeasurable
  have hnorm (x : X) : Summable (fun j => ‖f j x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hbound j x) hu
  have hint : Integrable (fun x => ∑' j, f j x) μ := by
    apply Integrable.of_bound hmeas (∑' j, u j)
    apply ae_of_all
    intro x
    exact (norm_tsum_le_tsum_norm (hnorm x)).trans
      (Summable.tsum_le_tsum (fun j => hbound j x) (hnorm x) hu)
  exact hint.congr (ae_of_all μ hpoint)

end IndexTheory.SpinCIndex
