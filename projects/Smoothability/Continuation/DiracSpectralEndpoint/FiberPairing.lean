import Continuation.DiracChiralTransport.NativeInclusion
import Continuation.SpinCCompatibility.HermitianEnergyCompatibility
import Smoothability.LinearAlgebra.PositiveSpinChiralHermitian

/-! Exact original chiral adjunction in the fiber Hermitian pairings. -/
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

/-- The genuine positive inclusion and projection are adjoint for the original fiber metrics. -/
theorem positiveNativeSpinorInclusion_pairing (x : M) (u : V₊ x)
    (v : s.spinorCore.Fiber x) :
    s.spinorHermitianFiber x (positiveNativeSpinorInclusion s x u) v =
      inner ℂ u (positiveNativeSpinorProjection s x v) := by
  have hi := positiveFiberEquiv_hermitian s x ((positiveFiberEquiv s x).symm u)
    (positiveChiralProjection v)
  rw [(positiveFiberEquiv s x).apply_symm_apply] at hi
  change _ = inner ℂ u (positiveFiberEquiv s x (positiveChiralProjection v))
  rw [hi]
  change spinorHermitian ((id (α := E₊) ((positiveFiberEquiv s x).symm u)) : S) v =
    spinorHermitian ((id (α := E₊) ((positiveFiberEquiv s x).symm u)) : S)
      (positiveChiralProjection v : S)
  simpa only [positiveChiralProjection_self, negativeChiralProjection_positive,
    Submodule.coe_zero, map_zero, LinearMap.zero_apply, add_zero] using
      spinorHermitian_chiralProjections
        ((id (α := E₊) ((positiveFiberEquiv s x).symm u)) : S) v

/-- The genuine negative inclusion and projection are adjoint for the original fiber metrics. -/
theorem negativeNativeSpinorInclusion_pairing (x : M) (u : V₋ x)
    (v : s.spinorCore.Fiber x) :
    s.spinorHermitianFiber x (negativeNativeSpinorInclusion s x u) v =
      inner ℂ u (negativeNativeSpinorProjection s x v) := by
  have hi := negativeFiberEquiv_hermitian s x ((negativeFiberEquiv s x).symm u)
    (negativeChiralProjection v)
  rw [(negativeFiberEquiv s x).apply_symm_apply] at hi
  change _ = inner ℂ u (negativeFiberEquiv s x (negativeChiralProjection v))
  rw [hi]
  change spinorHermitian ((id (α := E₋) ((negativeFiberEquiv s x).symm u)) : S) v =
    spinorHermitian ((id (α := E₋) ((negativeFiberEquiv s x).symm u)) : S)
      (negativeChiralProjection v : S)
  simpa only [negativeChiralProjection_self, positiveChiralProjection_negative,
    Submodule.coe_zero, map_zero, LinearMap.zero_apply, zero_add] using
      spinorHermitian_chiralProjections
        ((id (α := E₋) ((negativeFiberEquiv s x).symm u)) : S) v

end Smoothability.SpinSpinCCompatibility
