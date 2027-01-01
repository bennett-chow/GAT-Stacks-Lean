import Continuation.DiracQuadraticJet.OneForm
import Continuation.DiracSupertraceAlgebra.MatrixTrace
import TauCeti.Analysis.Normed.Module.Trace

/-! The quadratic second jet measured by the original complex chirality trace. -/
noncomputable section
open scoped Topology ContDiff
namespace Smoothability.PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "EndS" => S →L[ℂ] S
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- At a zero of a complex one-form, its weighted quadratic chirality trace has zero
value and first derivative. Its second derivative depends only on the one-form's first jet. -/
theorem chirality_trace_weighted_oneForm_quadratic_jet
    {A : V → W →L[ℝ] EndS} {Z : V → W} {p : V → ℝ} {x : V}
    (hA : ContDiffAt ℝ 2 A x) (hZ : ContDiffAt ℝ 2 Z x)
    (hp : ContDiffAt ℝ 2 p x) (hzero : A x = 0) :
    let τ := fun T : EndS => Matrix.trace (chirality * LinearMap.toMatrix' T.toLinearMap)
    let φ := fun y => p y • τ ((A y (Z y)).comp (A y (Z y)))
    φ x = 0 ∧ fderiv ℝ φ x = 0 ∧ ∀ X Y : V,
      fderiv ℝ (fun y => fderiv ℝ φ y X) x Y =
        p x • (τ ((fderiv ℝ A x X (Z x)).comp (fderiv ℝ A x Y (Z x))) +
          τ ((fderiv ℝ A x Y (Z x)).comp (fderiv ℝ A x X (Z x)))) := by
  let Γ : S →L[ℂ] S := (Matrix.toLin' chirality).toContinuousLinearMap
  let ℓ : EndS →L[ℂ] ℂ :=
    (TauCeti.traceCLM ℂ S).comp (ContinuousLinearMap.compL ℂ S S S Γ)
  let C : EndS →L[ℂ] EndS →L[ℂ] ℂ :=
    (ContinuousLinearMap.compL ℂ EndS EndS ℂ ℓ).comp (ContinuousLinearMap.compL ℂ S S S)
  let B : EndS →L[ℝ] EndS →L[ℝ] ℂ :=
    ((ContinuousLinearMap.restrictScalarsL ℂ EndS ℂ ℝ ℂ).comp C).restrictScalars ℝ
  have hB (T U : EndS) : B T U =
      Matrix.trace (chirality * LinearMap.toMatrix' (T.comp U).toLinearMap) := by
    change LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp (T.comp U).toLinearMap) = _
    rw [← Matrix.toLin'_toMatrix' (T.comp U).toLinearMap, ← Matrix.toLin'_mul,
      Matrix.trace_toLin'_eq, LinearMap.toMatrix'_toLin']
  simpa only [hB] using B.weighted_oneForm_quadratic_jet hA hZ hp hzero

end Smoothability.PositiveCliffordQuaternionic
