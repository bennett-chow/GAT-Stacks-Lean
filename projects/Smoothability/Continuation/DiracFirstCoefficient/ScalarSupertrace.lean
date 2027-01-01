import Continuation.DiracSupertraceAlgebra.NativeSupertrace
import Continuation.DiracSupertraceAlgebra.MatrixTrace

/-! Cancellation of scalar coefficients in the original positive-minus-negative trace. -/
noncomputable section
open Smoothability.PositiveCliffordQuaternionic
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
private local instance spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance spinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance spinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)

/-- Every scalar diagonal coefficient has zero original native graded trace. -/
theorem gaussianTraceCoefficient_sub_eq_zero_of_scalar
    (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (x : M) (k : ℕ) (a : ℂ)
    (hB : B k (x, x) = a • ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) :
    positiveGaussianTraceCoefficient s B x k - negativeGaussianTraceCoefficient s B x k = 0 := by
  rw [gaussianTraceCoefficient_sub_eq_chirality_trace s B x k, hB]
  let Γ : s.spinorCore.Fiber x →ₗ[ℂ] s.spinorCore.Fiber x := Matrix.toLin' chirality
  have hcomp : Γ.comp
      (a • ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)).toLinearMap = a • Γ := by
    ext v
    exact Γ.map_smul a v
  have ht : LinearMap.trace ℂ (s.spinorCore.Fiber x) Γ = 0 :=
    (Matrix.trace_toLin'_eq chirality).trans trace_chirality
  exact (congrArg (LinearMap.trace ℂ (s.spinorCore.Fiber x)) hcomp).trans
    ((map_smul (LinearMap.trace ℂ (s.spinorCore.Fiber x)) a Γ).trans
      ((congrArg (fun z : ℂ => a • z) ht).trans (smul_zero a)))

end Smoothability.SpinSpinCCompatibility
