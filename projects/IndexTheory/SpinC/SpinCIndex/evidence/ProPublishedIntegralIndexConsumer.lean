import SpinCIndex.evidence.ProPublishedIndexCoefficientConsumer
import SpinCIndex.evidence.ProPatchedLCDensityConsumer
import SpinCIndex.evidence.ProIndexFormAssemblyConsumer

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
open scoped Manifold ContDiff Topology NNReal
open IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
open IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProCompactCenterConsumer
open IndexTheory.SpinCIndex.ProFiniteLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProActualResidualBoundConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer
open IndexTheory.SpinCIndex.ProLocalGaussianSmoothConsumer
open DifferentialGeometry.Geometry.Connection
open IndexTheory.SpinCIndex.ProFiniteRemainderConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
open IndexTheory.Index.HermitianSectionL2
open DifferentialGeometry.Integral.Measure MeasureTheory ContinuousLinearMap
open IndexTheory.SpinCIndex.ProCompletedTwoRemainderConsumer
namespace IndexTheory.SpinCIndex.ProPublishedIntegralIndexConsumer
open ProCompletedKernelConsumer

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  {ι : Type*} {C : SpinCCocycle4 I M ι}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local instance : ∀ y, FiniteDimensional ℂ (C.positiveCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber y
local instance : ∀ y, CompleteSpace (C.positiveCore.Fiber y) :=
  fun y => FiniteDimensional.complete ℂ (C.positiveCore.Fiber y)
local instance : ∀ y, FiniteDimensional ℂ (C.negativeCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber y
local instance : ∀ y, CompleteSpace (C.negativeCore.Fiber y) :=
  fun y => FiniteDimensional.complete ℂ (C.negativeCore.Fiber y)

open ProCompletedFamilyRemainderConsumer ProHermitianSobolevAliasesConsumer
open ProHermitianH4KernelConsumer
open ProPublishedH4EvaluationConsumer ProPublishedH4NormConsumer
open ProPublishedH4ContinuityConsumer

open VariationWeitzenbock4

variable
  (qGlobal : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g qGlobal)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((qGlobal k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))
variable {P : Type*} [Fintype P]
  (ρ : SmoothPartitionOfUnity P I M Set.univ) (a b : P → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

open ProHermitianFamilyRemainderConsumer
open ProPublishedEnergySpacesConsumer ProPublishedH1CoreConsumer
open ProPublishedH4LiftConsumer ProPublishedFiniteKernelConsumer
open ProPublishedH4SpacesConsumer ProPublishedKernelIdentificationConsumer
open HermitianSectionH1 VariationWeitzenbock4

local notation "A" => perturbedGeometricForms g qGlobal hm hq β
local notation "Rframe" => perturbedGeometricForms_regularity g qGlobal hm hq β

open ProPublishedFamilyRemainderConsumer ProIntegratedOutputConsumer
open ProOriginalDiagonalPredicateConsumer ProIntegratedRemainderPredicateConsumer

open ProPublishedIntegratedRemainderConsumer ProPublishedFiniteKernelIndexConsumer
open ProOriginalIndexResultConsumer ProIntegratedIndexCoefficientConsumer
open ProPublishedH1IndexConsumer

open ProPublishedIndexCoefficientConsumer ProIndexFormAssemblyConsumer
open ProPatchedLCDensityConsumer ProLocalPotentialMatchConsumer ProChiralAlgebraConsumer
open ProLocalPairCurvatureConsumer ProLCSpinCurvatureConsumer ProCocycleMatrixCurvatureConsumer
open ProLocalIntrinsicJetConsumer
open DifferentialGeometry.Geometry.Curvature
open ProLocalCanonicalDensityConsumer ProLocalIntrinsicCenterJetConsumer

/-- Actual finite-kernel integral index formula for the original perturbed
connection. Analytic and heat hypotheses are proved internally. The original
smooth square, full potential match, determinant curvature normalization and
absolute orientation are still explicit geometric inputs. -/
theorem actualIndex_integral_of_geometric_inputs
    {Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hKp : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (Kp y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (hSquarep : ∀ s : PositiveSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracMinus A g qGlobal hm Rframe (smoothBundleDiracPlus A g qGlobal hm Rframe s)) y =
      -(rawBundleConnLap g (A).positiveCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        Kp y (toSection I (riemannianVolumeMeasure I M g) s y)))
    {Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hKn : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (Kn y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (hSquaren : ∀ s : NegativeSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracPlus A g qGlobal hm Rframe (smoothBundleDiracMinus A g qGlobal hm Rframe s)) y =
      -(rawBundleConnLap g (A).negativeCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        Kn y (toSection I (riemannianVolumeMeasure I M g) s y)))
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (qGlobal (C.indexAt c)) (branches c) A (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    (hV : ∀ c, closure (Vcenter c) ⊆ (data c).centerDomain ∧ IsCompact (closure (Vcenter c)))
    (hcover : ∀ x, ∃ c ∈ centers, x ∈ closure (Vcenter c))
    (F : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (hKmatch : ∀ j, ∀ x ∈ C.baseSet j,
      originalChiralAlgebraBlock (-canonicalPairPotential Kp Kn j x) =
        (diracPotential (metricScalarAt g x) (TwoFormWedge4.coordinates (F x)
          (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (qGlobal j x)))).toEuclideanLin.toContinuousLinearMap)
    (hFcartan : ∀ j, ∀ x ∈ C.baseSet j, ∀ a b : Fin 4,
      let Bt := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (qGlobal j x)
      originalDeterminantCartan A j
        (fun y => ((qGlobal j y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
        (fun y => ((qGlobal j y).toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1)) x =
          F x ![Bt a, Bt b])
    (o : ManifoldOrientation I M 4) (cForm : DifferentialForm I M 2)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (qGlobal j x)) = 1)
    (hChern : ∀ x : M, ∀ w : Fin 2 → TangentSpace I x,
      F x w = -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) * (cForm x w : ℂ))
    : IsFredholm (positiveDirac (C := C) g qGlobal hm hq β ρ a b ha hb) ∧
      ((positiveDirac (C := C) g qGlobal hm hq β ρ a b ha hb).toLinearMap.index : ℝ) =
        integralTopForm g o
          ((1 / 8 : ℝ) • DifferentialForm.wedge cForm cForm - (1 / 24 : ℝ) • metricPontryaginFourForm g) := by
  have hindex := actualIndex_coefficient_result g hEnorm qGlobal hm hq β ρ a b ha hb
    hKp hSquarep hKn hSquaren branches data Vcenter centers hV hcover
  apply originalIndex_eq_integralTopForm_of_coefficient g hEnorm A
    (Kp := Kp) (Kn := Kn) qGlobal branches data Vcenter centers
    (positiveDirac (C := C) g qGlobal hm hq β ρ a b ha hb) o _ hindex
  intro Up Un horig
  have hcovp := BundleConnectionSmooth4.positiveCovariantDerivative_contMDiff A g qGlobal Rframe
  have hcovn := BundleConnectionSmooth4.negativeCovariantDerivative_contMDiff A g qGlobal Rframe
  exact originalDiagonal_second_coefficient_eq_topFormDensity
    g hEnorm qGlobal hm hq (A).determinantForm (A).determinant_imaginary
    (A).determinant_overlap (Rframe).determinant_smooth
    branches data Vcenter centers hcovp hcovn Kp hKp Kn hKn Up Un horig
    F hKmatch hFcartan o cForm hvol hChern

#check @actualIndex_integral_of_geometric_inputs
#print axioms actualIndex_integral_of_geometric_inputs

end IndexTheory.SpinCIndex.ProPublishedIntegralIndexConsumer
