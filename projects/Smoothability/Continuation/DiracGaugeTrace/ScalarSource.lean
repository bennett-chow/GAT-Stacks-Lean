import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! Cancellation of the scalar and first-order terms in a weighted connection trace. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace ContinuousLinearMap
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For a functional vanishing on the identity and on a connection one-form germ,
the weighted second derivative of a scalar section retains only the quadratic connection term.
The derivative of the first coefficient includes the derivative of the vector field. -/
theorem scalar_oneForm_second_trace (ℓ : (E →L[ℂ] E) →L[ℝ] ℂ)
    (hId : ℓ (ContinuousLinearMap.id ℂ E) = 0)
    {A : V → V →L[ℝ] E →L[ℂ] E} {p : V → ℝ} {Y : V → V} {x : V}
    (hA : DifferentiableAt ℝ A x) (hp : ContDiffAt ℝ 2 p x)
    (hY : DifferentiableAt ℝ Y x)
    (htrace : ∀ᶠ y in 𝓝 x, ∀ Z : V, ℓ (A y Z) = 0) (X : V) :
    let U := fun y => (fderiv ℝ p y (Y y)) • ContinuousLinearMap.id ℂ E + p y • A y (Y y)
    ℓ (fderiv ℝ U x X + (A x X).comp (U x)) =
      p x • ℓ ((A x X).comp (A x (Y x))) := by
  dsimp only
  let U := fun y => (fderiv ℝ p y (Y y)) • ContinuousLinearMap.id ℂ E + p y • A y (Y y)
  have hp' : DifferentiableAt ℝ (fderiv ℝ p) x :=
    (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hU : DifferentiableAt ℝ U x :=
    ((hp'.clm_apply hY).smul (differentiableAt_const (c := ContinuousLinearMap.id ℂ E))).add
      ((hp.differentiableAt (by norm_num)).smul (hA.clm_apply hY))
  have hz : (fun y => ℓ (U y)) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    filter_upwards [htrace] with y hy
    simp only [U, map_add, map_smul, hId, hy, smul_zero, add_zero]
  have hd : ℓ (fderiv ℝ U x X) = 0 := by
    have h := ℓ.hasFDerivAt.comp x hU.hasFDerivAt
    have hzero := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x).congr_of_eventuallyEq hz
    exact congrArg (fun T : V →L[ℝ] ℂ => T X) (h.unique hzero)
  change ℓ (fderiv ℝ U x X + (A x X).comp (U x)) = _
  rw [map_add, hd, zero_add]
  simp only [U, comp_add, comp_smul, comp_id, map_add, map_smul,
    htrace.self_of_nhds X, smul_zero, zero_add]

end ContinuousLinearMap
