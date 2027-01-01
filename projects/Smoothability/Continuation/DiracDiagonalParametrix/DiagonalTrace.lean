import Continuation.DiracDiagonalParametrix.NativePolynomial
import Continuation.DiracHeatKernelTrace.FiberKernelTrace
import Continuation.DiracParametrixOperator.NativeMaps
import Continuation.DiracGaussianResidual.Polynomial
import Continuation.DiracChiralTransport.NativeInclusion
import Continuation.SpinCCompatibility.HermitianEnergyCompatibility
import Smoothability.LinearAlgebra.PositiveSpinChiralHermitian

/-! The exact diagonal ordinary trace polynomial in the original native fibers. -/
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

/-- The ordinary trace of the unchanged positive diagonal coefficient map. -/
def positiveGaussianTraceCoefficient (k : ℕ) : ℂ :=
  LinearMap.trace ℂ (V₊ x) (positiveGaussianCoefficient s B x x k).toLinearMap

/-- The ordinary trace of the unchanged negative diagonal coefficient map. -/
def negativeGaussianTraceCoefficient (k : ℕ) : ℂ :=
  LinearMap.trace ℂ (V₋ x) (negativeGaussianCoefficient s B x x k).toLinearMap

/-- On the original zero-phase diagonal with cutoff one, the actual positive trace is
exactly the prescribed finite coefficient polynomial with normalization (4*pi*t)^(-2). -/
theorem positiveGaussianParametrix_trace_diagonal (he : e x x = 0) (hη : η (x, x) = 1) :
    LinearMap.trace ℂ (V₊ x) (positiveGaussianParametrix s e η B N t x x).toLinearMap =
      (((4 * Real.pi * t) ^ (-2 : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (N + 1), (t ^ k : ℝ) • positiveGaussianTraceCoefficient s B x k := by
  have h := congrArg (ContinuousLinearMap.finiteComplexTrace (F := V₊ x))
    (positiveGaussianParametrix_eq_sum s e η B N t x x)
  simpa only [ContinuousLinearMap.map_smul_of_tower, map_sum,
    ContinuousLinearMap.finiteComplexTrace_apply, he, hη, neg_zero, zero_div,
    Real.exp_zero, mul_one, one_mul, show -(4 : ℝ) / 2 = -2 by norm_num,
    RCLike.real_smul_eq_coe_mul (K := ℂ)] using! h

/-- The original negative trace has the same exact diagonal normalization and its own
unchanged projected coefficient polynomial. -/
theorem negativeGaussianParametrix_trace_diagonal (he : e x x = 0) (hη : η (x, x) = 1) :
    LinearMap.trace ℂ (V₋ x) (negativeGaussianParametrix s e η B N t x x).toLinearMap =
      (((4 * Real.pi * t) ^ (-2 : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (N + 1), (t ^ k : ℝ) • negativeGaussianTraceCoefficient s B x k := by
  have h := congrArg (ContinuousLinearMap.finiteComplexTrace (F := V₋ x))
    (negativeGaussianParametrix_eq_sum s e η B N t x x)
  simpa only [ContinuousLinearMap.map_smul_of_tower, map_sum,
    ContinuousLinearMap.finiteComplexTrace_apply, he, hη, neg_zero, zero_div,
    Real.exp_zero, mul_one, one_mul, show -(4 : ℝ) / 2 = -2 by norm_num,
    RCLike.real_smul_eq_coe_mul (K := ℂ)] using! h

end Smoothability.SpinSpinCCompatibility
