import SpinCIndex.evidence.ProCompletedFamilyRemainderConsumer
import SpinCIndex.evidence.ProPublishedH4ContinuityConsumer
import SpinCIndex.evidence.ProPublishedH4NormConsumer
import SpinCIndex.evidence.ProPublishedH4SpacesConsumer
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
namespace IndexTheory.SpinCIndex.ProHermitianFamilyRemainderConsumer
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
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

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
open ProPublishedH4SpacesConsumer
open ProPublishedH4EvaluationConsumer ProPublishedH4NormConsumer
open ProPublishedH4ContinuityConsumer

variable {P : Type*} [Fintype P]
  (ρ : SmoothPartitionOfUnity P I M Set.univ) (a b : P → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

section Positive

/-- Specialize the finite-family remainder to the original H4 completion.
Its evaluation, norm law, continuity, density and faithfulness are proved here
from their original producers. Only the natural squared-resolvent diagram
and original geometric/energy inputs remain explicit. -/
theorem finitePositiveHermitianH4Heat_two_opNorm_remainder
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (qGlobal : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g qGlobal) (R : SpinCFrameRegularity4 A g qGlobal)
    (hSquare : ∀ s : PositiveSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracMinus A g qGlobal hmatch R (smoothBundleDiracPlus A g qGlobal hmatch R s)) y =
      -(rawBundleConnLap g A.positiveCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] PositiveL2Space C g) (D : V →L[ℂ] NegativeL2Space C g)
    (core : SmoothEnergyCore (E := PositiveSmoothL2 C g) (E' := NegativeSmoothL2 C g)
      inc D
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g qGlobal hmatch R)
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g qGlobal hmatch R))
    (hsource : core.sourceEmbedding = positiveSmoothEmbedding C g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖inc v‖^2 + ‖D v‖^2)
    (hc : IsCompactOperator inc) (hd : DenseRange inc)
    (Q : PositiveL2Space C g →L[ℂ]
      positiveH4Space (C := C) g ρ a b ha hb)
    (hQ : (positiveH4Inclusion (C := C) g ρ a b ha hb).comp Q = energyResolvent inc D h ^ 2)
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (qGlobal (C.indexAt c)) (branches c) A (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    (hV : ∀ c, closure (Vcenter c) ⊆ (data c).centerDomain ∧ IsCompact (closure (Vcenter c))) :
    ∃ Cb ≥ 0, ∀ c ∈ centers, ∀ p : (data c).centerDomain,
      (p : M) ∈ closure (Vcenter c) → ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ x,
      ∃ U : C.positiveCore.Fiber p →L[ℂ] C.positiveCore.Fiber x,
        (∀ η, U η = localPositiveParametrixTime (data c) (fun y => (K y).restrictScalars ℝ)
          2 (p, positiveChartCoframe C (C.indexAt c) p η) T x) ∧
        ‖completedSpectralKernel (energyEigenbasis inc D h hc hd)
          (energyEigenrate inc D h) Q 2 (positiveH4Evaluation (C := C) g ρ a b ha hb) T x p - U‖ ≤ Cb * T := by
  obtain ⟨Be, _, hEval⟩ := positiveH4Evaluation_uniform (C := C) g ρ a b ha hb
  have faithful := positiveH4_faithful (C := C) g ρ a b ha hb
  have bound := finitePositiveCompletedHeat_two_opNorm_remainder g hEnorm A hcov hK
    qGlobal hmatch R hSquare inc D core hsource h hc hd
    (positiveH4Inclusion (C := C) g ρ a b ha hb)
    faithful.1 Q hQ
    (positiveH4SmoothLift (C := C) g ρ a b ha hb)
    faithful.2 (positiveH4Evaluation (C := C) g ρ a b ha hb)
    (positiveH4Evaluation_smooth (C := C) g ρ a b ha hb)
    (fun w => (positiveH4_integral_norm (C := C) g ρ a b ha hb w).1)
    (fun w => (positiveH4_integral_norm (C := C) g ρ a b ha hb w).2)
    (positiveH4_continuous (C := C) g ρ a b ha hb)
    Be hEval branches data Vcenter centers hV
  exact bound

#check @finitePositiveHermitianH4Heat_two_opNorm_remainder
#print axioms finitePositiveHermitianH4Heat_two_opNorm_remainder

end Positive

section Negative

/-- Specialize the finite-family remainder to the original H4 completion.
Its evaluation, norm law, continuity, density and faithfulness are proved here
from their original producers. Only the natural squared-resolvent diagram
and original geometric/energy inputs remain explicit. -/
theorem finiteNegativeHermitianH4Heat_two_opNorm_remainder
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (qGlobal : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g qGlobal) (R : SpinCFrameRegularity4 A g qGlobal)
    (hSquare : ∀ s : NegativeSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracPlus A g qGlobal hmatch R (smoothBundleDiracMinus A g qGlobal hmatch R s)) y =
      -(rawBundleConnLap g A.negativeCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] NegativeL2Space C g) (D : V →L[ℂ] PositiveL2Space C g)
    (core : SmoothEnergyCore (E := NegativeSmoothL2 C g) (E' := PositiveSmoothL2 C g)
      inc D
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g qGlobal hmatch R)
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g qGlobal hmatch R))
    (hsource : core.sourceEmbedding = negativeSmoothEmbedding C g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖inc v‖^2 + ‖D v‖^2)
    (hc : IsCompactOperator inc) (hd : DenseRange inc)
    (Q : NegativeL2Space C g →L[ℂ]
      negativeH4Space (C := C) g ρ a b ha hb)
    (hQ : (negativeH4Inclusion (C := C) g ρ a b ha hb).comp Q = energyResolvent inc D h ^ 2)
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (qGlobal (C.indexAt c)) (branches c) A (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    (hV : ∀ c, closure (Vcenter c) ⊆ (data c).centerDomain ∧ IsCompact (closure (Vcenter c))) :
    ∃ Cb ≥ 0, ∀ c ∈ centers, ∀ p : (data c).centerDomain,
      (p : M) ∈ closure (Vcenter c) → ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ x,
      ∃ U : C.negativeCore.Fiber p →L[ℂ] C.negativeCore.Fiber x,
        (∀ η, U η = localNegativeParametrixTime (data c) (fun y => (K y).restrictScalars ℝ)
          2 (p, negativeChartCoframe C (C.indexAt c) p η) T x) ∧
        ‖completedSpectralKernel (energyEigenbasis inc D h hc hd)
          (energyEigenrate inc D h) Q 2 (negativeH4Evaluation (C := C) g ρ a b ha hb) T x p - U‖ ≤ Cb * T := by
  obtain ⟨Be, _, hEval⟩ := negativeH4Evaluation_uniform (C := C) g ρ a b ha hb
  have faithful := negativeH4_faithful (C := C) g ρ a b ha hb
  have bound := finiteNegativeCompletedHeat_two_opNorm_remainder g hEnorm A hcov hK
    qGlobal hmatch R hSquare inc D core hsource h hc hd
    (negativeH4Inclusion (C := C) g ρ a b ha hb)
    faithful.1 Q hQ
    (negativeH4SmoothLift (C := C) g ρ a b ha hb)
    faithful.2 (negativeH4Evaluation (C := C) g ρ a b ha hb)
    (negativeH4Evaluation_smooth (C := C) g ρ a b ha hb)
    (fun w => (negativeH4_integral_norm (C := C) g ρ a b ha hb w).1)
    (fun w => (negativeH4_integral_norm (C := C) g ρ a b ha hb w).2)
    (negativeH4_continuous (C := C) g ρ a b ha hb)
    Be hEval branches data Vcenter centers hV
  exact bound

#check @finiteNegativeHermitianH4Heat_two_opNorm_remainder
#print axioms finiteNegativeHermitianH4Heat_two_opNorm_remainder

end Negative

end IndexTheory.SpinCIndex.ProHermitianFamilyRemainderConsumer
