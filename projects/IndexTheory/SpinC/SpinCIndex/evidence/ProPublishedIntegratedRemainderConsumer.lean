import SpinCIndex.evidence.ProPublishedFamilyRemainderConsumer
import SpinCIndex.evidence.ProIntegratedOutputConsumer

/-! Original finite-cover integration for the actual spinor kernels.
The chiral trace integrability and uniform remainder are supplied by their
independent analytic producers. No index or characteristic number is used. -/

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
namespace IndexTheory.SpinCIndex.ProPublishedIntegratedRemainderConsumer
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

/-- The actual finite kernels have the original global coefficient families
and an integrable O(t) remainder whose integral tends to zero. Only the
original square and smooth potential inputs remain; all Sobolev, heat and
kernel contracts are constructed. The independent Fredholm index is not used. -/
theorem actualFiniteKernel_integrated_remainder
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
    (hcover : ∀ x, ∃ c ∈ centers, x ∈ closure (Vcenter c)) :
    ∃ Up : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x,
      ∃ Un : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x,
        OriginalDiagonalFamilies g hEnorm A (Kp := Kp) (Kn := Kn)
          qGlobal branches data Vcenter centers Up Un ∧
        IntegratedDiagonalRemainder4 (riemannianVolumeMeasure I M g)
          (fun t x => actualPositiveFiniteKernel (C := C) g qGlobal hm hq β ρ a b ha hb t x x)
          (fun t x => actualNegativeFiniteKernel (C := C) g qGlobal hm hq β ρ a b ha hb t x x)
          Up Un := by
  have hcovp := BundleConnectionSmooth4.positiveCovariantDerivative_contMDiff A g qGlobal Rframe
  have hcovn := BundleConnectionSmooth4.negativeCovariantDerivative_contMDiff A g qGlobal Rframe
  refine exists_originalDiagonalFamilies_integrated_remainder g hEnorm A
    hcovp hKp hcovn hKn qGlobal branches data Vcenter centers hV hcover
    (actualPositiveFiniteKernel (C := C) g qGlobal hm hq β ρ a b ha hb)
    (actualNegativeFiniteKernel (C := C) g qGlobal hm hq β ρ a b ha hb) ?_ ?_
  · obtain ⟨Cp, hCp, hp⟩ := actualPositiveFiniteKernel_family_remainder
      g hEnorm qGlobal hm hq β ρ a b ha hb hKp hSquarep branches data Vcenter centers hV
    obtain ⟨Cn, hCn, hn⟩ := actualNegativeFiniteKernel_family_remainder
      g hEnorm qGlobal hm hq β ρ a b ha hb hKn hSquaren branches data Vcenter centers hV
    refine ⟨Cp + Cn, add_nonneg hCp hCn, ?_, ?_⟩
    · intro c hc p hpv T hT hT1 x
      obtain ⟨U, hU, hu⟩ := hp c hc p hpv T hT hT1 x
      refine ⟨U, hU, hu.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCn) hT.le
    · intro c hc p hpv T hT hT1 x
      obtain ⟨U, hU, hu⟩ := hn c hc p hpv T hT hT1 x
      refine ⟨U, hU, hu.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCp) hT.le
  · intro t ht
    exact (actualPositiveFiniteKernel_trace (C := C) g qGlobal hm hq β ρ a b ha hb t ht).1.sub
      (actualNegativeFiniteKernel_trace (C := C) g qGlobal hm hq β ρ a b ha hb t ht).1

#check @actualFiniteKernel_integrated_remainder
#print axioms actualFiniteKernel_integrated_remainder

end IndexTheory.SpinCIndex.ProPublishedIntegratedRemainderConsumer
