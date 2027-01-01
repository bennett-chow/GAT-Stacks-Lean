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

/-- The supplied cutoff Gaussian polynomial as a map between its original full fibers. -/
def spinorGaussianParametrix : s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber y :=
  η (x, y) • bundleGaussianPolynomial
    (V := fun z => s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber z)
    4 (e x) (fun k z => B k (x, z)) N t y

/-- Application is the literal original cutoff Gaussian polynomial on the source vector. -/
theorem spinorGaussianParametrix_apply (v : s.spinorCore.Fiber x) :
    spinorGaussianParametrix s e η B N t x y v =
      η (x, y) • bundleGaussianPolynomial (V := s.spinorCore.Fiber) 4 (e x)
        (fun k z => B k (x, z) v) N t y := by
  simp only [spinorGaussianParametrix, bundleGaussianPolynomial, smul_apply,
    sum_apply]

/-- The actual positive source inclusion and target projection of the same Gaussian map. -/
def positiveGaussianParametrix : V₊ x →L[ℂ] V₊ y :=
  (positiveNativeSpinorProjection s y).comp
    ((spinorGaussianParametrix s e η B N t x y).comp (positiveNativeSpinorInclusion s x))

/-- Positive application retains the same full-spinor coefficients and Gaussian. -/
theorem positiveGaussianParametrix_apply (v : V₊ x) :
    positiveGaussianParametrix s e η B N t x y v =
      positiveNativeSpinorProjection s y
        (η (x, y) • bundleGaussianPolynomial (V := s.spinorCore.Fiber) 4 (e x)
          (fun k z => B k (x, z) (positiveNativeSpinorInclusion s x v)) N t y) :=
  congrArg (positiveNativeSpinorProjection s y)
    (spinorGaussianParametrix_apply s e η B N t x y (positiveNativeSpinorInclusion s x v))

/-- The actual negative source inclusion and target projection of the same Gaussian map. -/
def negativeGaussianParametrix : V₋ x →L[ℂ] V₋ y :=
  (negativeNativeSpinorProjection s y).comp
    ((spinorGaussianParametrix s e η B N t x y).comp (negativeNativeSpinorInclusion s x))

/-- Negative application retains the same full-spinor coefficients and Gaussian. -/
theorem negativeGaussianParametrix_apply (v : V₋ x) :
    negativeGaussianParametrix s e η B N t x y v =
      negativeNativeSpinorProjection s y
        (η (x, y) • bundleGaussianPolynomial (V := s.spinorCore.Fiber) 4 (e x)
          (fun k z => B k (x, z) (negativeNativeSpinorInclusion s x v)) N t y) :=
  congrArg (negativeNativeSpinorProjection s y)
    (spinorGaussianParametrix_apply s e η B N t x y (negativeNativeSpinorInclusion s x v))

end Smoothability.SpinSpinCCompatibility
