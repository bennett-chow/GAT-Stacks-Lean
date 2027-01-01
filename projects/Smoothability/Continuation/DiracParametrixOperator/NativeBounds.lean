import Continuation.DiracParametrixOperator.NativeMaps
import Continuation.DiracParametrixOperator.NativeEnergy
import Continuation.DiracParametrixOperator.ProjectedNorm
import Continuation.DiracGaussianResidual.Polynomial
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

/-- The original full-source energy-ball remainder controls the positive operator norm. -/
theorem norm_positiveGaussianParametrix_sub_le (K : V₊ x →L[ℂ] V₊ y) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ v : s.spinorCore.Fiber x, (s.spinorHermitianFiber x v v).re ≤ 1 →
      ‖positiveNativeSpinorProjection s y
        (η (x, y) • bundleGaussianPolynomial (V := s.spinorCore.Fiber) 4 (e x)
        (fun k z => B k (x, z) v) N t y) -
        K (positiveNativeSpinorProjection s x v)‖ ≤ C) :
    ‖positiveGaussianParametrix s e η B N t x y - K‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_projected_remainder_le
    (fun v => (s.spinorHermitianFiber x v v).re)
    (positiveNativeSpinorInclusion s x) (positiveNativeSpinorProjection s x)
    (positiveNativeSpinorProjection s y)
    (positiveNativeSpinorInclusion_energy s x) (positiveNativeSpinorProjection_inclusion s x)
    (spinorGaussianParametrix s e η B N t x y) K C hC
  intro v hv
  simpa only [spinorGaussianParametrix_apply] using! h v hv

/-- The original full-source energy-ball remainder controls the negative operator norm. -/
theorem norm_negativeGaussianParametrix_sub_le (K : V₋ x →L[ℂ] V₋ y) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ v : s.spinorCore.Fiber x, (s.spinorHermitianFiber x v v).re ≤ 1 →
      ‖negativeNativeSpinorProjection s y
        (η (x, y) • bundleGaussianPolynomial (V := s.spinorCore.Fiber) 4 (e x)
        (fun k z => B k (x, z) v) N t y) -
        K (negativeNativeSpinorProjection s x v)‖ ≤ C) :
    ‖negativeGaussianParametrix s e η B N t x y - K‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_projected_remainder_le
    (fun v => (s.spinorHermitianFiber x v v).re)
    (negativeNativeSpinorInclusion s x) (negativeNativeSpinorProjection s x)
    (negativeNativeSpinorProjection s y)
    (negativeNativeSpinorInclusion_energy s x) (negativeNativeSpinorProjection_inclusion s x)
    (spinorGaussianParametrix s e η B N t x y) K C hC
  intro v hv
  simpa only [spinorGaussianParametrix_apply] using! h v hv

end Smoothability.SpinSpinCCompatibility
