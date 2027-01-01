import Continuation.DiracDiagonalParametrix.DiagonalTrace
import Continuation.DiracDiagonalParametrix.NativePolynomial
import Continuation.DiracHeatKernelTrace.FiberKernelTrace
import Continuation.DiracParametrixOperator.NativeMaps
import Continuation.DiracGaussianResidual.Polynomial
import Continuation.DiracChiralTransport.NativeInclusion
import Continuation.SpinCCompatibility.HermitianEnergyCompatibility
import Smoothability.LinearAlgebra.PositiveSpinChiralHermitian

/-! The original rank-two zeroth traces and their exact cancellation. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
attribute [local instance] NativeChiralCompatibility_local_1 NativeChiralCompatibility_local_2
  NativeChiralCompatibility_local_3 NativeChiralCompatibility_local_4
  NativeChiralCompatibility_local_5 NativeChiralCompatibility_local_6
  NativeChiralCompatibility_local_7 NativeChiralCompatibility_local_8
  NativeChiralCompatibility_local_9 NativeChiralCompatibility_local_10
  NativeChiralCompatibility_local_11 NativeChiralCompatibility_local_12
  NativeChiralCompatibility_local_13 NativeChiralCompatibility_local_14
  NativeChiralCompatibility_local_15
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
local notation "E₊" => Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ)
local notation "E₋" => Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)

private local instance fullSpinorNorm (z : M) : NormedAddCommGroup (s.spinorCore.Fiber z) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance fullSpinorComplexSpace (z : M) : NormedSpace ℂ (s.spinorCore.Fiber z) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance fullSpinorRealSpace (z : M) : NormedSpace ℝ (s.spinorCore.Fiber z) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance fullSpinorTower (z : M) : IsScalarTower ℝ ℂ (s.spinorCore.Fiber z) :=
  inferInstanceAs (IsScalarTower ℝ ℂ S)

open DifferentialGeometry.Analysis.HeatEquation
variable (e : M → M → ℝ) (η : M × M → ℝ)
  (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
  (N : ℕ) (t : ℝ) (x y : M)

private local instance positiveFiberFinite (z : M) : FiniteDimensional ℂ (V₊ z) :=
  VectorBundle.finiteDimensional ℂ Spin4.positiveSpinors V₊ z
private local instance negativeFiberFinite (z : M) : FiniteDimensional ℂ (V₋ z) :=
  VectorBundle.finiteDimensional ℂ Spin4.negativeSpinors V₋ z

/-- The actual positive zeroth diagonal trace is exactly two. -/
theorem positiveGaussianTraceCoefficient_zero (hB : B 0 (x, x) =
    ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) :
    positiveGaussianTraceCoefficient s B x 0 = 2 := by
  rw [positiveGaussianTraceCoefficient, positiveGaussianCoefficient_zero s B x hB]
  change LinearMap.trace ℂ (V₊ x) LinearMap.id = 2
  rw [LinearMap.trace_id, Spin4.SpinCCocycle4.positiveFiber_finrank]
  norm_num

/-- The actual negative zeroth diagonal trace is exactly two. -/
theorem negativeGaussianTraceCoefficient_zero (hB : B 0 (x, x) =
    ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) :
    negativeGaussianTraceCoefficient s B x 0 = 2 := by
  rw [negativeGaussianTraceCoefficient, negativeGaussianCoefficient_zero s B x hB]
  change LinearMap.trace ℂ (V₋ x) LinearMap.id = 2
  rw [LinearMap.trace_id, Spin4.SpinCCocycle4.negativeFiber_finrank]
  norm_num

/-- The unchanged positive-minus-negative zeroth diagonal coefficient cancels exactly. -/
theorem gaussianTraceCoefficient_zero_sub (hB : B 0 (x, x) =
    ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) :
    positiveGaussianTraceCoefficient s B x 0 - negativeGaussianTraceCoefficient s B x 0 = 0 := by
  rw [positiveGaussianTraceCoefficient_zero s B x hB,
    negativeGaussianTraceCoefficient_zero s B x hB, sub_self]

end Smoothability.SpinSpinCCompatibility
