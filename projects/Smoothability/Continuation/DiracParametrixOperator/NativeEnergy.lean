import Continuation.DiracSpectralEndpoint.FiberPairing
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

/-- The actual positive inclusion preserves the original full-spinor Hermitian energy. -/
theorem positiveNativeSpinorInclusion_energy (x : M) (v : V₊ x) :
    (s.spinorHermitianFiber x (positiveNativeSpinorInclusion s x v)
      (positiveNativeSpinorInclusion s x v)).re = ‖v‖ ^ 2 := by
  rw [positiveNativeSpinorInclusion_pairing, positiveNativeSpinorProjection_inclusion]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm

/-- The actual negative inclusion preserves the original full-spinor Hermitian energy. -/
theorem negativeNativeSpinorInclusion_energy (x : M) (v : V₋ x) :
    (s.spinorHermitianFiber x (negativeNativeSpinorInclusion s x v)
      (negativeNativeSpinorInclusion s x v)).re = ‖v‖ ^ 2 := by
  rw [negativeNativeSpinorInclusion_pairing, negativeNativeSpinorProjection_inclusion]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm

end Smoothability.SpinSpinCCompatibility
