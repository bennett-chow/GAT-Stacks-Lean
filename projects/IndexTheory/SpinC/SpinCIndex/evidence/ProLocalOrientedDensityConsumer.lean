import SpinCIndex.evidence.ProLocalCanonicalDensityConsumer
import SpinCIndex.evidence.ProOrientedDensityNormalizationConsumer

/-! Conversion of a PROVED local curvature output to the actual oriented
characteristic-form density. The full natural LC consumer supplies the local
output by theorem application. No geometric producer is constructed here. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Integral.Measure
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
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProFramedSliceConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open IndexTheory.SpinCIndex.ProLocalNativeCoefficientConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open IndexTheory.SpinCIndex.ProLocalComplexCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalDiagonalColumnConsumer
open IndexTheory.SpinCIndex.ProLocalLeadingCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalModelCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalColumnFieldConsumer
open IndexTheory.SpinCIndex.ProLocalLaplacianConsumer
open IndexTheory.SpinCIndex.ProActualDensityTraceConsumer
open IndexTheory.SpinCIndex.ProChiralAlgebraConsumer
open IndexTheory.SpinCIndex.ProPairedCoefficientConsumer
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProLocalDensityConsumer
open IndexTheory.SpinCIndex.ProLocalPotentialMatchConsumer
open IndexTheory.SpinCIndex.ProLocalDirectionsConsumer
open IndexTheory.SpinCIndex.ProCanonicalModelBasisConsumer
namespace IndexTheory.SpinCIndex.ProLocalOrientedDensityConsumer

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

local instance : ∀ y, FiniteDimensional ℂ (C.positiveCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber y
local instance : ∀ y, FiniteDimensional ℂ (C.negativeCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber y

variable (d : OriginalLocalSpinorData g hEnorm q B A i)
  (hcovp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
  (hcovn : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
  (Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y)
  (hKp : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
    (fun y => (⟨y, (Kp y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
      (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
  (Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y)
  (hKn : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
    (fun y => (⟨y, (Kn y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
      (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
  (p : d.centerDomain)


open IndexTheory.SpinCIndex.ProLocalCanonicalDensityConsumer
open IndexTheory.SpinCIndex.ProOrientedDensityNormalizationConsumer
open DifferentialGeometry.DifferentialForm

/-- Turn the proved local curvature result into the SAME oriented top-form
value. The volume calibration retains absolute orientation; the unsquared
Chern comparison retains the determinant connection sign. -/
theorem localActualDensity_to_topFormDensity
    (F : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (o : ManifoldOrientation I M 4) (cForm : DifferentialForm I M 2)
    (hlocal : LocalCanonicalDensityResult d hcovp hcovn Kp hKp Kn hKn p F)
    (hvol : metricVolumeFormAt g o p
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q p)) = 1)
    (hF : ∀ w : Fin 2 → TangentSpace I (p : M),
      F p w = -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) * (cForm p w : ℂ)) :
    ((4 * Real.pi)^2)⁻¹ * chiralRealTrace
      (localPositiveModelCoefficient d hcovp hKp p 2 p,
       localNegativeModelCoefficient d hcovn hKn p 2 p) =
      topFormDensity g o
        ((1 / 8 : ℝ) • wedge cForm cForm - (1 / 24 : ℝ) • metricPontryaginFourForm g) p := by
  exact hlocal.trans (originalCurvatureDensity_eq_topFormDensity g o cForm p (F p)
    (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q p)) hvol hF)

#check @localActualDensity_to_topFormDensity
#print axioms localActualDensity_to_topFormDensity
end IndexTheory.SpinCIndex.ProLocalOrientedDensityConsumer
