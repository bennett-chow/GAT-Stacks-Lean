import Continuation.DiracDiagonalParametrix.DiagonalTrace
import Smoothability.LinearAlgebra.PositiveSpinChiralCoordinates
import Continuation.DiracDiagonalParametrix.NativePolynomial
import Continuation.DiracHeatKernelTrace.FiberKernelTrace
import Continuation.DiracParametrixOperator.NativeMaps
import Continuation.DiracGaussianResidual.Polynomial
import Continuation.DiracChiralTransport.NativeInclusion
import Continuation.SpinCCompatibility.HermitianEnergyCompatibility
import Smoothability.LinearAlgebra.PositiveSpinChiralHermitian

/-! Original native supertraces as full-fiber chirality-weighted ordinary traces. -/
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

private local instance fullFiberFinite (z : M) : FiniteDimensional ℂ (s.spinorCore.Fiber z) :=
  inferInstanceAs (FiniteDimensional ℂ S)

/-- The original native projections reconstruct the original chirality with its exact sign. -/
theorem nativeSpinorInclusions_projections_sub (z : s.spinorCore.Fiber x) :
    positiveNativeSpinorInclusion s x (positiveNativeSpinorProjection s x z) -
      negativeNativeSpinorInclusion s x (negativeNativeSpinorProjection s x z) =
        chirality *ᵥ z := by
  change ((id (α := E₊) ((positiveFiberEquiv s x).symm
    (positiveFiberEquiv s x (positiveChiralProjection z)))) : S) -
    ((id (α := E₋) ((negativeFiberEquiv s x).symm
      (negativeFiberEquiv s x (negativeChiralProjection z)))) : S) = chirality *ᵥ z
  have hsub (v : S) : (positiveChiralProjection v : S) -
      (negativeChiralProjection v : S) = chirality *ᵥ v := by
    rw [positiveChiralProjection_coe, negativeChiralProjection_coe, chirality_mulVec]
    ext i
    fin_cases i <;> simp
  exact (congrArg₂ (fun (p : E₊) (m : E₋) => (p : S) - (m : S))
    ((positiveFiberEquiv s x).symm_apply_apply _)
    ((negativeFiberEquiv s x).symm_apply_apply _)).trans (hsub (id (α := S) z))

/-- The actual positive-minus-negative trace equals the ordinary trace of the same full
coefficient composed with the original chirality. No comparison fiber is substituted. -/
theorem gaussianTraceCoefficient_sub_eq_chirality_trace (k : ℕ) :
    positiveGaussianTraceCoefficient s B x k - negativeGaussianTraceCoefficient s B x k =
      LinearMap.trace ℂ (s.spinorCore.Fiber x)
        ((Matrix.toLin' chirality).comp (B k (x, x)).toLinearMap) := by
  let Ip := (positiveNativeSpinorInclusion s x).toLinearMap
  let In := (negativeNativeSpinorInclusion s x).toLinearMap
  let Pp := (positiveNativeSpinorProjection s x).toLinearMap
  let Pn := (negativeNativeSpinorProjection s x).toLinearMap
  let T := (B k (x, x)).toLinearMap
  let Γ : s.spinorCore.Fiber x →ₗ[ℂ] s.spinorCore.Fiber x := Matrix.toLin' chirality
  change LinearMap.trace ℂ (V₊ x) (Pp.comp (T.comp Ip)) -
    LinearMap.trace ℂ (V₋ x) (Pn.comp (T.comp In)) =
      LinearMap.trace ℂ (s.spinorCore.Fiber x) (Γ.comp T)
  have hp : LinearMap.trace ℂ (V₊ x) (Pp.comp (T.comp Ip)) =
      LinearMap.trace ℂ (s.spinorCore.Fiber x) (Ip.comp (Pp.comp T)) := by
    simpa only [LinearMap.comp_assoc] using LinearMap.trace_comp_comm' Ip (Pp.comp T)
  have hn : LinearMap.trace ℂ (V₋ x) (Pn.comp (T.comp In)) =
      LinearMap.trace ℂ (s.spinorCore.Fiber x) (In.comp (Pn.comp T)) := by
    simpa only [LinearMap.comp_assoc] using LinearMap.trace_comp_comm' In (Pn.comp T)
  rw [hp, hn, ← map_sub]
  congr 1
  ext z
  change positiveNativeSpinorInclusion s x
      (positiveNativeSpinorProjection s x (B k (x, x) z)) -
    negativeNativeSpinorInclusion s x
      (negativeNativeSpinorProjection s x (B k (x, x) z)) = Γ (T z)
  exact nativeSpinorInclusions_projections_sub s x (B k (x, x) z)

end Smoothability.SpinSpinCCompatibility
