import SpinCIndex.evidence.ProPublishedIntrinsicIndexConsumer
import SpinCIndex.evidence.ProPublishedPotentialBlockConsumer
import SpinCIndex.evidence.ProPublishedChernFormConsumer
import SpinCIndex.evidence.ProPublishedConstructedIndexConsumer
import SpinCIndex.evidence.ProPublishedNegativeSquareConsumer
import SpinCIndex.evidence.ProPublishedDeterminantCartanConsumer
import SpinCIndex.evidence.ProIntrinsicPotentialMatchConsumer
import SpinCIndex.evidence.ProPublishedIntegralIndexConsumer
import SpinCIndex.evidence.ProRegularFiniteFamilyConsumer
import SpinCIndex.evidence.ProConstructedIndexResultConsumer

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
namespace IndexTheory.SpinCIndex.ProPublishedChernWeilIndexConsumer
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

open ProRegularFiniteFamilyConsumer ProConstructedIndexResultConsumer
open ProPublishedIntegralIndexConsumer

open ProPublishedConstructedIndexConsumer ProPublishedPositiveSquareConsumer
open ProPublishedNegativeSquareConsumer ProPublishedDeterminantCartanConsumer
open ProIntrinsicPotentialMatchConsumer
open IndexTheory.Index.DeterminantCurvatureVariation4

open ProPublishedIntrinsicIndexConsumer ProPublishedPotentialFieldsConsumer
open ProPublishedPotentialBlockConsumer ProPublishedChernFormConsumer

include hEnorm in
/-- Actual original complex Fredholm index and normalized form integral. All
heat, local-cover, square, potential-field and curvature matches are constructed
inside the proof. The supplied form normalization and absolute orientation
remain visible; no cohomological pairing theorem is assumed here. -/
theorem actualIndex_integral_normalized
    (o : ManifoldOrientation I M 4) (cForm : DifferentialForm I M 2)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (qGlobal j x)) = 1)
    (hChern : ∀ x : M, ∀ w : Fin 2 → TangentSpace I x,
      curvatureForm g qGlobal hm hq β x w = -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) * (cForm x w : ℂ))
    : IsFredholm (positiveDirac (C := C) g qGlobal hm hq β ρ a b ha hb) ∧
      ((positiveDirac (C := C) g qGlobal hm hq β ρ a b ha hb).toLinearMap.index : ℝ) =
        integralTopForm g o
          ((1 / 8 : ℝ) • DifferentialForm.wedge cForm cForm -
            (1 / 24 : ℝ) • metricPontryaginFourForm g) := by
  exact actualIndex_integral_of_intrinsic_match g hEnorm qGlobal hm hq β ρ a b ha hb
    (actualPositivePotential_smooth g qGlobal hm hq β)
    (actualNegativePotential_smooth g qGlobal hm hq β)
    (actualPotentials_full_match g qGlobal hm hq β) o cForm hvol hChern

include hEnorm in
/-- Chern--Weil integral index formula for the actual A_beta family, using its
constructed normalized real determinant-curvature form. Only compatibility
with the supplied absolute orientation remains as a geometric comparison;
arbitrary supplied-connection realization and integral topology are separate. -/
theorem actualIndex_integral_chernWeil
    (o : ManifoldOrientation I M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (qGlobal j x)) = 1)
    : IsFredholm (positiveDirac (C := C) g qGlobal hm hq β ρ a b ha hb) ∧
      ((positiveDirac (C := C) g qGlobal hm hq β ρ a b ha hb).toLinearMap.index : ℝ) =
        integralTopForm g o
          ((1 / 8 : ℝ) • DifferentialForm.wedge (actualFirstChernForm g qGlobal hm hq β)
            (actualFirstChernForm g qGlobal hm hq β) -
            (1 / 24 : ℝ) • metricPontryaginFourForm g) := by
  exact actualIndex_integral_normalized g hEnorm qGlobal hm hq β ρ a b ha hb o
    (actualFirstChernForm g qGlobal hm hq β) hvol
    (actualFirstChernForm_normalization g qGlobal hm hq β)

#check @actualIndex_integral_normalized
#print axioms actualIndex_integral_normalized
#check @actualIndex_integral_chernWeil
#print axioms actualIndex_integral_chernWeil

end IndexTheory.SpinCIndex.ProPublishedChernWeilIndexConsumer
