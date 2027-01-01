import SpinCIndex.evidence.ProHermitianFamilyRemainderConsumer
import SpinCIndex.evidence.ProPublishedFiniteKernelConsumer
import SpinCIndex.evidence.ProPublishedKernelIdentificationConsumer
import IndexTheory.Index.SpinCBundleConnectionSmooth4

/-! The completed local remainder on the actual published H1/H4 spinor spaces.
All analytic completion inputs are constructed, with the same original Dirac
operator, determinant perturbation, volume and squared-resolvent lift.
The original square identity and smooth complex potential remain visible. -/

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
namespace IndexTheory.SpinCIndex.ProPublishedFamilyRemainderConsumer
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

/-- The same actual chiral finite kernel has a uniform through-a2
remainder on the supplied finite local family. No Sobolev regularity,
evaluation, summability, heat-kernel existence or index theorem is assumed. -/
theorem actualPositiveFiniteKernel_family_remainder
    {K : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (hSquare : ∀ s : PositiveSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracMinus A g qGlobal hm Rframe (smoothBundleDiracPlus A g qGlobal hm Rframe s)) y =
      -(rawBundleConnLap g (A).positiveCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (qGlobal (C.indexAt c)) (branches c) A (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    (hV : ∀ c, closure (Vcenter c) ⊆ (data c).centerDomain ∧ IsCompact (closure (Vcenter c))) :
    ∃ Cb ≥ 0, ∀ c ∈ centers, ∀ p : (data c).centerDomain,
      (p : M) ∈ closure (Vcenter c) → ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ x,
      ∃ U : C.positiveCore.Fiber p →L[ℂ] C.positiveCore.Fiber x,
        (∀ η, U η = localPositiveParametrixTime (data c) (fun y => (K y).restrictScalars ℝ)
          2 (p, positiveChartCoframe C (C.indexAt c) p η) T x) ∧
        ‖actualPositiveFiniteKernel (C := C) g qGlobal hm hq β ρ a b ha hb T x p - U‖ ≤ Cb * T := by
  have hcov := BundleConnectionSmooth4.positiveCovariantDerivative_contMDiff A g qGlobal Rframe
  let core := actualPositiveCore (C := C) g qGlobal hm hq β ρ a b ha hb
  have hsource := (actualPositiveCore_embeddings (C := C) g qGlobal hm hq β ρ a b ha hb).1
  have compact_dense := positiveInclusion_compact_dense (C := C) g ρ a b ha hb
  have hQ := positiveH4ResolventLift_power (C := C) g qGlobal hm hq β ρ a b ha hb
  have bound := finitePositiveHermitianH4Heat_two_opNorm_remainder g hEnorm A ρ a b ha hb
    hcov hK qGlobal hm Rframe hSquare
    (positiveInclusion (C := C) g ρ a b ha hb)
    (positiveDirac (C := C) g qGlobal hm hq β ρ a b ha hb)
    core hsource (positiveCoercive (C := C) g qGlobal hm hq β ρ a b ha hb)
    compact_dense.1 compact_dense.2
    (positiveH4ResolventLift (C := C) g qGlobal hm hq β ρ a b ha hb) hQ
    branches data Vcenter centers hV
  simpa only [actualPositiveFiniteKernel_eq_completed,
    ProPublishedEnergySpectrumConsumer.actualPositiveEigenbasis] using bound

#check @actualPositiveFiniteKernel_family_remainder
#print axioms actualPositiveFiniteKernel_family_remainder

/-- The same actual chiral finite kernel has a uniform through-a2
remainder on the supplied finite local family. No Sobolev regularity,
evaluation, summability, heat-kernel existence or index theorem is assumed. -/
theorem actualNegativeFiniteKernel_family_remainder
    {K : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (hSquare : ∀ s : NegativeSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracPlus A g qGlobal hm Rframe (smoothBundleDiracMinus A g qGlobal hm Rframe s)) y =
      -(rawBundleConnLap g (A).negativeCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (qGlobal (C.indexAt c)) (branches c) A (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    (hV : ∀ c, closure (Vcenter c) ⊆ (data c).centerDomain ∧ IsCompact (closure (Vcenter c))) :
    ∃ Cb ≥ 0, ∀ c ∈ centers, ∀ p : (data c).centerDomain,
      (p : M) ∈ closure (Vcenter c) → ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ x,
      ∃ U : C.negativeCore.Fiber p →L[ℂ] C.negativeCore.Fiber x,
        (∀ η, U η = localNegativeParametrixTime (data c) (fun y => (K y).restrictScalars ℝ)
          2 (p, negativeChartCoframe C (C.indexAt c) p η) T x) ∧
        ‖actualNegativeFiniteKernel (C := C) g qGlobal hm hq β ρ a b ha hb T x p - U‖ ≤ Cb * T := by
  have hcov := BundleConnectionSmooth4.negativeCovariantDerivative_contMDiff A g qGlobal Rframe
  let core := actualNegativeCore (C := C) g qGlobal hm hq β ρ a b ha hb
  have hsource := (actualNegativeCore_embeddings (C := C) g qGlobal hm hq β ρ a b ha hb).1
  have compact_dense := negativeInclusion_compact_dense (C := C) g ρ a b ha hb
  have hQ := negativeH4ResolventLift_power (C := C) g qGlobal hm hq β ρ a b ha hb
  have bound := finiteNegativeHermitianH4Heat_two_opNorm_remainder g hEnorm A ρ a b ha hb
    hcov hK qGlobal hm Rframe hSquare
    (negativeInclusion (C := C) g ρ a b ha hb)
    (negativeDirac (C := C) g qGlobal hm hq β ρ a b ha hb)
    core hsource (negativeCoercive (C := C) g qGlobal hm hq β ρ a b ha hb)
    compact_dense.1 compact_dense.2
    (negativeH4ResolventLift (C := C) g qGlobal hm hq β ρ a b ha hb) hQ
    branches data Vcenter centers hV
  simpa only [actualNegativeFiniteKernel_eq_completed,
    ProPublishedEnergySpectrumConsumer.actualNegativeEigenbasis] using bound

#check @actualNegativeFiniteKernel_family_remainder
#print axioms actualNegativeFiniteKernel_family_remainder

end IndexTheory.SpinCIndex.ProPublishedFamilyRemainderConsumer
