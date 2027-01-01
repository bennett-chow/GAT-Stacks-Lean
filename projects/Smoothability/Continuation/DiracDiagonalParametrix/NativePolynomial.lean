import Continuation.DiracParametrixOperator.NativeMaps
import Continuation.DiracGaussianResidual.Polynomial
import Continuation.DiracChiralTransport.NativeInclusion
import Continuation.SpinCCompatibility.HermitianEnergyCompatibility
import Smoothability.LinearAlgebra.PositiveSpinChiralHermitian

/-! The exact finite coefficient polynomial of the original projected Gaussian. -/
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

/-- The original coefficient map with its actual positive source inclusion and target projection. -/
def positiveGaussianCoefficient (k : ℕ) : V₊ x →L[ℂ] V₊ y :=
  (positiveNativeSpinorProjection s y).comp
    ((B k (x, y)).comp (positiveNativeSpinorInclusion s x))

/-- The original coefficient map with its actual negative source inclusion and target projection. -/
def negativeGaussianCoefficient (k : ℕ) : V₋ x →L[ℂ] V₋ y :=
  (negativeNativeSpinorProjection s y).comp
    ((B k (x, y)).comp (negativeNativeSpinorInclusion s x))

/-- The actual positive Gaussian map is exactly the original projected coefficient polynomial. -/
theorem positiveGaussianParametrix_eq_sum :
    positiveGaussianParametrix s e η B N t x y =
      (η (x, y) * ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
        Real.exp (-e x y / (2 * t)))) •
        ∑ k ∈ Finset.range (N + 1), t ^ k • positiveGaussianCoefficient s B x y k := by
  ext v
  simp only [positiveGaussianParametrix_apply, bundleGaussianPolynomial,
    positiveGaussianCoefficient, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.map_smul_of_tower, map_sum, smul_smul]

/-- The actual negative Gaussian map is exactly the original projected coefficient polynomial. -/
theorem negativeGaussianParametrix_eq_sum :
    negativeGaussianParametrix s e η B N t x y =
      (η (x, y) * ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
        Real.exp (-e x y / (2 * t)))) •
        ∑ k ∈ Finset.range (N + 1), t ^ k • negativeGaussianCoefficient s B x y k := by
  ext v
  simp only [negativeGaussianParametrix_apply, bundleGaussianPolynomial,
    negativeGaussianCoefficient, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.map_smul_of_tower, map_sum, smul_smul]

/-- The prescribed full zeroth diagonal identity gives the exact positive identity map. -/
theorem positiveGaussianCoefficient_zero (hB : B 0 (x, x) =
    ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) :
    positiveGaussianCoefficient s B x x 0 = ContinuousLinearMap.id ℂ (V₊ x) := by
  ext v
  change positiveNativeSpinorProjection s x (B 0 (x, x)
    (positiveNativeSpinorInclusion s x v)) = v
  rw [hB, ContinuousLinearMap.id_apply, positiveNativeSpinorProjection_inclusion]

/-- The prescribed full zeroth diagonal identity gives the exact negative identity map. -/
theorem negativeGaussianCoefficient_zero (hB : B 0 (x, x) =
    ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) :
    negativeGaussianCoefficient s B x x 0 = ContinuousLinearMap.id ℂ (V₋ x) := by
  ext v
  change negativeNativeSpinorProjection s x (B 0 (x, x)
    (negativeNativeSpinorInclusion s x v)) = v
  rw [hB, ContinuousLinearMap.id_apply, negativeNativeSpinorProjection_inclusion]

end Smoothability.SpinSpinCCompatibility
