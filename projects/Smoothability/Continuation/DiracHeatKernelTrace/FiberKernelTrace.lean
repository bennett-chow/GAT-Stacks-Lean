import Continuation.DiracHeatKernel.SectionKernel
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Complex finite-fiber traces of the actual rank-one kernel series

This continuous trace is used only on finite-dimensional fibers, not on the
infinite-dimensional section Hilbert space. Its value is the ordinary complex
linear trace of the same fiber endomorphism.
-/

noncomputable section

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- The ordinary complex trace as a continuous linear functional on finite
fiber endomorphisms. -/
def finiteComplexTrace : (F →L[ℂ] F) →L[ℂ] ℂ :=
  ((LinearMap.trace ℂ F).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap

/-- The continuous trace retains the original complex-linear endomorphism. -/
theorem finiteComplexTrace_apply (T : F →L[ℂ] F) :
    finiteComplexTrace T = LinearMap.trace ℂ F T.toLinearMap := rfl

/-- A diagonal rank-one operator has trace equal to the squared fiber norm. -/
theorem finiteComplexTrace_rankOne (v : F) :
    finiteComplexTrace (InnerProductSpace.rankOne ℂ v v) = (‖v‖ ^ 2 : ℝ) := by
  rw [finiteComplexTrace_apply, InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ _).symm

end ContinuousLinearMap

namespace IndexTheory.SpinCIndex

variable {ι X : Type*} {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [∀ x, FiniteDimensional ℂ (E x)]

/-- The trace of the convergent original fiber kernel is the sum of the
weighted squared section norms, with complex normalization. -/
theorem spectralSectionKernel_trace_hasSum
    (ψ : ι → ∀ x, E x) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hψ : ∀ j x, ‖ψ j x‖ ≤ C * (rate j + 1) ^ m)
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (x : X) :
    HasSum (fun j => ((Real.exp (-t * rate j) * ‖ψ j x‖ ^ 2 : ℝ) : ℂ))
      (LinearMap.trace ℂ (E x) (spectralSectionKernel ψ rate t x x).toLinearMap) := by
  let : ∀ x, CompleteSpace (E x) := fun x => FiniteDimensional.complete ℂ (E x)
  have h := (hasSum_spectralSectionKernel ψ rate hrate C hC m hψ ht hs x x).mapL
    (ContinuousLinearMap.finiteComplexTrace (F := E x))
  apply h.congr_fun
  intro j
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
    ContinuousLinearMap.finiteComplexTrace_rankOne, smul_eq_mul, Complex.ofReal_mul]
  rfl

end IndexTheory.SpinCIndex
