import Continuation.DiracTraceContinuity.NativeContinuity
import Smoothability.Topology.TangentSpinorL2
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Continuation.DiracTraceContinuity.BundleTrace
import Continuation.DiracDiagonalParametrix.DiagonalTrace
import Continuation.DiracDiagonalParametrix.NativePolynomial
import Continuation.DiracHeatKernelTrace.FiberKernelTrace
import Continuation.DiracParametrixOperator.NativeMaps
import Continuation.DiracGaussianResidual.Polynomial
import Continuation.DiracChiralTransport.NativeInclusion
import Continuation.SpinCCompatibility.HermitianEnergyCompatibility
import Smoothability.LinearAlgebra.PositiveSpinChiralHermitian

/-! Integrability of the original diagonal coefficient traces against metric volume. -/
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

open MeasureTheory
variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) (k : ℕ)

/-- The original positive complex coefficient trace is integrable in the original metric volume. -/
theorem integrable_positiveGaussianTraceCoefficient
    (hB : Continuous (fun p : TotalSpace S s.spinorCore.Fiber =>
      TotalSpace.mk' S p.proj (B k (p.proj, p.proj) p.2))) :
    Integrable (fun x => positiveGaussianTraceCoefficient s B x k) s.metricVolume :=
  (continuous_positiveGaussianTraceCoefficient s B k hB).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The same integrability holds for the original negative complex coefficient trace. -/
theorem integrable_negativeGaussianTraceCoefficient
    (hB : Continuous (fun p : TotalSpace S s.spinorCore.Fiber =>
      TotalSpace.mk' S p.proj (B k (p.proj, p.proj) p.2))) :
    Integrable (fun x => negativeGaussianTraceCoefficient s B x k) s.metricVolume :=
  (continuous_negativeGaussianTraceCoefficient s B k hB).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Smoothability.SpinSpinCCompatibility
