import Continuation.DiracGaugeTrace.ScalarSource
import Continuation.DiracSupertraceAlgebra.MatrixTrace
import TauCeti.Analysis.Normed.Module.Trace

/-! Scalar-source cancellation for the original chirality-weighted complex trace. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace Smoothability.PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The original chirality trace of a scalar section's second connection derivative
is its scalar factor times the quadratic connection trace. No density Hessian is assumed. -/
theorem chirality_trace_scalar_oneForm_second
    {A : V → V →L[ℝ] S →L[ℂ] S} {p : V → ℝ} {Y : V → V} {x : V}
    (hA : DifferentiableAt ℝ A x) (hp : ContDiffAt ℝ 2 p x)
    (hY : DifferentiableAt ℝ Y x)
    (htrace : ∀ᶠ y in 𝓝 x, ∀ Z : V,
      Matrix.trace (chirality * LinearMap.toMatrix' (A y Z).toLinearMap) = 0) (X : V) :
    let U := fun y => (fderiv ℝ p y (Y y)) • ContinuousLinearMap.id ℂ S + p y • A y (Y y)
    Matrix.trace (chirality * LinearMap.toMatrix'
      (fderiv ℝ U x X + (A x X).comp (U x)).toLinearMap) =
      p x • Matrix.trace (chirality * LinearMap.toMatrix'
        ((A x X).comp (A x (Y x))).toLinearMap) := by
  let Γ : S →L[ℂ] S := (Matrix.toLin' chirality).toContinuousLinearMap
  let ℓ : (S →L[ℂ] S) →L[ℝ] ℂ :=
    ((TauCeti.traceCLM ℂ S).comp (ContinuousLinearMap.compL ℂ S S S Γ)).restrictScalars ℝ
  have hℓ (T : S →L[ℂ] S) :
      ℓ T = Matrix.trace (chirality * LinearMap.toMatrix' T.toLinearMap) := by
    change LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp T.toLinearMap) = _
    rw [← Matrix.toLin'_toMatrix' T.toLinearMap, ← Matrix.toLin'_mul,
      Matrix.trace_toLin'_eq, LinearMap.toMatrix'_toLin']
  have hid : ℓ (ContinuousLinearMap.id ℂ S) = 0 := by
    change LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp (LinearMap.id)) = 0
    rw [LinearMap.comp_id, Matrix.trace_toLin'_eq, trace_chirality]
  have ht : ∀ᶠ y in 𝓝 x, ∀ Z : V, ℓ (A y Z) = 0 :=
    htrace.mono fun y hy Z => (hℓ (A y Z)).trans (hy Z)
  simpa only [hℓ] using
    ContinuousLinearMap.scalar_oneForm_second_trace ℓ hid hA hp hY ht X

end Smoothability.PositiveCliffordQuaternionic
