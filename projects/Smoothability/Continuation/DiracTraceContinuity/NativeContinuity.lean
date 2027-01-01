import Continuation.DiracTraceContinuity.BundleTrace
import Continuation.DiracDiagonalParametrix.DiagonalTrace
import Continuation.DiracDiagonalParametrix.NativePolynomial
import Continuation.DiracHeatKernelTrace.FiberKernelTrace
import Continuation.DiracParametrixOperator.NativeMaps
import Continuation.DiracGaussianResidual.Polynomial
import Continuation.DiracChiralTransport.NativeInclusion
import Continuation.SpinCCompatibility.HermitianEnergyCompatibility
import Smoothability.LinearAlgebra.PositiveSpinChiralHermitian

/-! Continuity of the original projected diagonal coefficient traces. -/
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

variable (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
  (k : ℕ)

/-- The ordinary trace of the original positive coefficient is continuous whenever its
original diagonal full-spinor action is continuous. -/
theorem continuous_positiveGaussianTraceCoefficient
    (hB : Continuous (fun p : TotalSpace S s.spinorCore.Fiber =>
      TotalSpace.mk' S p.proj (B k (p.proj, p.proj) p.2))) :
    Continuous (fun x => positiveGaussianTraceCoefficient s B x k) := by
  have hi := (contMDiff_positiveNativeSpinorInclusion s).continuous
  have hp := (contMDiff_positiveNativeSpinorProjection s).continuous
  apply Bundle.continuous_trace_of_continuous_total (F := Spin4.positiveSpinors)
    (fun x => positiveGaussianCoefficient s B x x k)
  simpa only [positiveGaussianCoefficient, ContinuousLinearMap.comp_apply] using!
    hp.comp (hB.comp hi)

/-- The ordinary trace of the original negative coefficient has the same intrinsic continuity. -/
theorem continuous_negativeGaussianTraceCoefficient
    (hB : Continuous (fun p : TotalSpace S s.spinorCore.Fiber =>
      TotalSpace.mk' S p.proj (B k (p.proj, p.proj) p.2))) :
    Continuous (fun x => negativeGaussianTraceCoefficient s B x k) := by
  have hi := (contMDiff_negativeNativeSpinorInclusion s).continuous
  have hp := (contMDiff_negativeNativeSpinorProjection s).continuous
  apply Bundle.continuous_trace_of_continuous_total (F := Spin4.negativeSpinors)
    (fun x => negativeGaussianCoefficient s B x x k)
  simpa only [negativeGaussianCoefficient, ContinuousLinearMap.comp_apply] using!
    hp.comp (hB.comp hi)

end Smoothability.SpinSpinCCompatibility
