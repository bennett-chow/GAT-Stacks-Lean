import Continuation.DiracParametrixOperator.NativeMaps
import Continuation.DiracParametrixOperator.TraceBound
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

private local instance positiveFiberFinite (z : M) : FiniteDimensional ℂ (V₊ z) :=
  VectorBundle.finiteDimensional ℂ Spin4.positiveSpinors V₊ z
private local instance negativeFiberFinite (z : M) : FiniteDimensional ℂ (V₋ z) :=
  VectorBundle.finiteDimensional ℂ Spin4.negativeSpinors V₋ z

/-- In the original positive fiber the ordinary trace error is at most twice the
original operator norm bound, with its exact complex rank two. -/
theorem norm_trace_positiveGaussianParametrix_sub_le (K : V₊ x →L[ℂ] V₊ x) (C : ℝ)
    (h : ‖positiveGaussianParametrix s e η B N t x x - K‖ ≤ C) :
    ‖LinearMap.trace ℂ (V₊ x) (positiveGaussianParametrix s e η B N t x x).toLinearMap -
      LinearMap.trace ℂ (V₊ x) K.toLinearMap‖ ≤ 2 * C := by
  have ht := ContinuousLinearMap.norm_trace_sub_le_finrank_mul_norm
    (positiveGaussianParametrix s e η B N t x x) K
  have hb := ht.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  simpa only [Spin4.SpinCCocycle4.positiveFiber_finrank, Nat.cast_ofNat] using hb

/-- In the original negative fiber the ordinary trace error is at most twice the
original operator norm bound, with its exact complex rank two. -/
theorem norm_trace_negativeGaussianParametrix_sub_le (K : V₋ x →L[ℂ] V₋ x) (C : ℝ)
    (h : ‖negativeGaussianParametrix s e η B N t x x - K‖ ≤ C) :
    ‖LinearMap.trace ℂ (V₋ x) (negativeGaussianParametrix s e η B N t x x).toLinearMap -
      LinearMap.trace ℂ (V₋ x) K.toLinearMap‖ ≤ 2 * C := by
  have ht := ContinuousLinearMap.norm_trace_sub_le_finrank_mul_norm
    (negativeGaussianParametrix s e η B N t x x) K
  have hb := ht.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  simpa only [Spin4.SpinCCocycle4.negativeFiber_finrank, Nat.cast_ofNat] using hb

end Smoothability.SpinSpinCCompatibility
