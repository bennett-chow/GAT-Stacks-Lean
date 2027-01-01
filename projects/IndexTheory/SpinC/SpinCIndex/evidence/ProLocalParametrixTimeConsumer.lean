import SpinCIndex.evidence.ProLocalGaussianSmoothConsumer
import SpinCIndex.evidence.ProLocalParametrixConsumer
import IndexTheory.Analysis.BundleGaussianPolynomial

/-! Actual real-time parametrices and their genuine fiberwise time derivatives.

Positive-time equality retains the SAME finite parametrix and all coefficients.
The real-time formula is totalized by Lean arithmetic; no regularity at zero
is claimed. This is not the global-square or residual estimate. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedParameterConsumer
open IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
open IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProOpenCoefficientConsumer
open IndexTheory.SpinCIndex.ProJointSmoothL2Consumer
open IndexTheory.Index.HermitianSectionL2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.HeatEquation MeasureTheory
open Filter DifferentialGeometry.Geometry.Connection
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open IndexTheory.SpinCIndex.ProLocalSourceParameterConsumer
open IndexTheory.SpinCIndex.ProLocalCompactGeometryConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
open IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer
open IndexTheory.SpinCIndex.ProSupportedSectionConsumer
open IndexTheory.SpinCIndex.FamilyCutoffProbe
open IndexTheory.SpinCIndex.ProLocalGaussianSmoothConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixConsumer
namespace IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)


variable {g hEnorm q B A} {i : ι}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors

private theorem gaussian_power_four (x : ℝ) : x ^ (-(4 : ℝ) / 2) = (x ^ 2)⁻¹ := by
  rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg_natCast]
  simp only [zpow_neg, zpow_natCast]

/-- The actual finite parametrix as an ordinary real-time function. -/
def localPositiveParametrixTime
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (N : ℕ)
    (p : d.centerDomain × positiveSpinors) (t : ℝ) (y : M) : C.positiveCore.Fiber y :=
  bundleGaussianPolynomial 4 (fun y => jointBranchPhase g hEnorm B ((p.1 : M), y))
    (fun k y => localPositiveCutoffCoefficient d K (fun _ => p.2) k p.1 y) N t y

/-- The real-time formula is exactly the already constructed positive-time
parametrix, with the SAME heat prefactor and cutoff coefficients. -/
theorem localPositiveParametrixTime_eq
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (N : ℕ)
    (p : d.centerDomain × positiveSpinors) (t : positiveTimeDomain) (y : M) :
    localPositiveParametrixTime d K N p t y = localPositiveParametrix d K N (p, t) y := by
  simp only [localPositiveParametrixTime, bundleGaussianPolynomial, gaussian_power_four,
    localPositiveParametrix, mul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact smul_comm _ _ _

/-- The explicit actual time-derivative section, including the prefactor
and Gaussian derivatives and every finite polynomial derivative. -/
def localPositiveParametrixTimeDerivative
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (N : ℕ)
    (p : d.centerDomain × positiveSpinors) (t : ℝ) (y : M) : C.positiveCore.Fiber y :=
  (((4 * Real.pi * t) ^ 2)⁻¹ *
      Real.exp (-jointBranchPhase g hEnorm B ((p.1 : M), y) / (2 * t))) •
    ((jointBranchPhase g hEnorm B ((p.1 : M), y) / (2 * t ^ 2) - 4 / (2 * t)) •
        (∑ k ∈ Finset.range (N + 1), t ^ k •
          localPositiveCutoffCoefficient d K (fun _ => p.2) k p.1 y) +
      ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) •
        localPositiveCutoffCoefficient d K (fun _ => p.2) k p.1 y)

/-- The derivative is proved from the actual Gaussian finite sum, rather
than imposed as a section equation. This holds for every positive time. -/
theorem localPositiveParametrixTime_hasDerivAt
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (N : ℕ)
    (p : d.centerDomain × positiveSpinors) (y : M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => localPositiveParametrixTime d K N p r y)
      (localPositiveParametrixTimeDerivative d K N p t y) t := by
  simpa only [localPositiveParametrixTime, localPositiveParametrixTimeDerivative,
    gaussian_power_four] using
    hasDerivAt_bundleGaussianPolynomial 4
      (fun y => jointBranchPhase g hEnorm B ((p.1 : M), y))
      (fun k y => localPositiveCutoffCoefficient d K (fun _ => p.2) k p.1 y) N y ht

#check @localPositiveParametrixTime
#print localPositiveParametrixTime
#print axioms localPositiveParametrixTime
#check @localPositiveParametrixTime_eq
#print axioms localPositiveParametrixTime_eq
#check @localPositiveParametrixTimeDerivative
#print localPositiveParametrixTimeDerivative
#print axioms localPositiveParametrixTimeDerivative
#check @localPositiveParametrixTime_hasDerivAt
#print axioms localPositiveParametrixTime_hasDerivAt

/-- The actual finite parametrix as an ordinary real-time function. -/
def localNegativeParametrixTime
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (N : ℕ)
    (p : d.centerDomain × negativeSpinors) (t : ℝ) (y : M) : C.negativeCore.Fiber y :=
  bundleGaussianPolynomial 4 (fun y => jointBranchPhase g hEnorm B ((p.1 : M), y))
    (fun k y => localNegativeCutoffCoefficient d K (fun _ => p.2) k p.1 y) N t y

/-- The real-time formula is exactly the already constructed positive-time
parametrix, with the SAME heat prefactor and cutoff coefficients. -/
theorem localNegativeParametrixTime_eq
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (N : ℕ)
    (p : d.centerDomain × negativeSpinors) (t : positiveTimeDomain) (y : M) :
    localNegativeParametrixTime d K N p t y = localNegativeParametrix d K N (p, t) y := by
  simp only [localNegativeParametrixTime, bundleGaussianPolynomial, gaussian_power_four,
    localNegativeParametrix, mul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact smul_comm _ _ _

/-- The explicit actual time-derivative section, including the prefactor
and Gaussian derivatives and every finite polynomial derivative. -/
def localNegativeParametrixTimeDerivative
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (N : ℕ)
    (p : d.centerDomain × negativeSpinors) (t : ℝ) (y : M) : C.negativeCore.Fiber y :=
  (((4 * Real.pi * t) ^ 2)⁻¹ *
      Real.exp (-jointBranchPhase g hEnorm B ((p.1 : M), y) / (2 * t))) •
    ((jointBranchPhase g hEnorm B ((p.1 : M), y) / (2 * t ^ 2) - 4 / (2 * t)) •
        (∑ k ∈ Finset.range (N + 1), t ^ k •
          localNegativeCutoffCoefficient d K (fun _ => p.2) k p.1 y) +
      ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) •
        localNegativeCutoffCoefficient d K (fun _ => p.2) k p.1 y)

/-- The derivative is proved from the actual Gaussian finite sum, rather
than imposed as a section equation. This holds for every positive time. -/
theorem localNegativeParametrixTime_hasDerivAt
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (N : ℕ)
    (p : d.centerDomain × negativeSpinors) (y : M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => localNegativeParametrixTime d K N p r y)
      (localNegativeParametrixTimeDerivative d K N p t y) t := by
  simpa only [localNegativeParametrixTime, localNegativeParametrixTimeDerivative,
    gaussian_power_four] using
    hasDerivAt_bundleGaussianPolynomial 4
      (fun y => jointBranchPhase g hEnorm B ((p.1 : M), y))
      (fun k y => localNegativeCutoffCoefficient d K (fun _ => p.2) k p.1 y) N y ht

#check @localNegativeParametrixTime
#print localNegativeParametrixTime
#print axioms localNegativeParametrixTime
#check @localNegativeParametrixTime_eq
#print axioms localNegativeParametrixTime_eq
#check @localNegativeParametrixTimeDerivative
#print localNegativeParametrixTimeDerivative
#print axioms localNegativeParametrixTimeDerivative
#check @localNegativeParametrixTime_hasDerivAt
#print axioms localNegativeParametrixTime_hasDerivAt

end IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
