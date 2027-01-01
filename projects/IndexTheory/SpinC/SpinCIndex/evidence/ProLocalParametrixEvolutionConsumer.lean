import SpinCIndex.evidence.ProLocalParametrixResidualConsumer
import SpinCIndex.evidence.ProLocalParametrixL2DerivativeConsumer
import SpinCIndex.evidence.ProLocalGaussianSmoothConsumer
import SpinCIndex.evidence.ProLocalParametrixConsumer
import SpinCIndex.evidence.ProLocalParametrixTimeConsumer
import SpinCIndex.evidence.ProLocalParametrixDerivativeConsumer

/-! Actual parametrix evolution in the ORIGINAL complex Hilbert completion.

The original smooth section, raw spatial operator and genuine residual are
retained. The global Dirac-square/closed-graph identification remains separate. -/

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
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
open IndexTheory.SpinCIndex.ProJointL2ContinuityConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixDerivativeConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixL2DerivativeConsumer
namespace IndexTheory.SpinCIndex.ProLocalParametrixEvolutionConsumer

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

/-- The actual finite parametrix solves its forced evolution equation in the
original L2 completion. L is the actual raw connection Laplacian minus K;
turning -L into the original closed Dirac square is still a Pro producer. -/
theorem localPositiveParametrix_originalL2_evolution [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain × positiveSpinors) :
    ∃ σ : ℝ → PositiveSmoothL2 C g,
      ∃ ℓ ρ : positiveTimeDomain → PositiveSmoothL2 C g,
      (∀ t > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ t) y =
        localPositiveParametrixTime d K N p t y) ∧
      (∀ t y, toSection I (riemannianVolumeMeasure I M g) (ℓ t) y =
        rawBundleConnLap g A.positiveCovariantDerivative (localPositiveParametrix d K N (p, t)) y -
          K y (localPositiveParametrix d K N (p, t) y)) ∧
      (∀ t y, toSection I (riemannianVolumeMeasure I M g) (ρ t) y =
        localPositiveParametrixResidual d K N (p, t) y) ∧
      ∀ t : positiveTimeDomain,
        HasDerivAt (fun r => positiveSmoothEmbedding C g (σ r))
          (positiveSmoothEmbedding C g (ℓ t) + positiveSmoothEmbedding C g (ρ t)) (t : ℝ) := by
  obtain ⟨σ, τ, hσ, hτ, hd⟩ := localPositiveParametrix_hasDerivAt_originalL2 d hcov hK N p
  obtain ⟨l, hl, _⟩ := localPositiveParametrix_iterate_smoothL2 d hcov hK N 1
  obtain ⟨f, hf, _⟩ := localPositiveParametrixResidual_iterate_L2_continuous d hcov hK N 0
  let ℓ : positiveTimeDomain → PositiveSmoothL2 C g := fun t => l (p, t)
  let ρ : positiveTimeDomain → PositiveSmoothL2 C g := fun t => f (p, t)
  have hℓ (t : positiveTimeDomain) (y : M) :
      toSection I (riemannianVolumeMeasure I M g) (ℓ t) y =
        rawBundleConnLap g A.positiveCovariantDerivative (localPositiveParametrix d K N (p, t)) y -
          K y (localPositiveParametrix d K N (p, t) y) := by
    simpa only [ℓ, Function.iterate_one] using hl (p, t) y
  have hρ (t : positiveTimeDomain) (y : M) :
      toSection I (riemannianVolumeMeasure I M g) (ρ t) y =
        localPositiveParametrixResidual d K N (p, t) y := by
    simpa only [ρ, Function.iterate_zero, id_eq] using hf (p, t) y
  refine ⟨σ, ℓ, ρ, hσ, hℓ, hρ, ?_⟩
  intro t
  have heq : τ t = ℓ t + ρ t := by
    apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g) (τ t) y =
      toSection I (riemannianVolumeMeasure I M g) (ℓ t) y +
        toSection I (riemannianVolumeMeasure I M g) (ρ t) y
    rw [hτ, hℓ, hρ]
    simp only [localPositiveParametrixResidual]
    abel
  have h := hd t
  rw [heq, (positiveSmoothEmbedding C g).map_add] at h
  exact h

#check @localPositiveParametrix_originalL2_evolution
#print axioms localPositiveParametrix_originalL2_evolution

/-- The actual finite parametrix solves its forced evolution equation in the
original L2 completion. L is the actual raw connection Laplacian minus K;
turning -L into the original closed Dirac square is still a Pro producer. -/
theorem localNegativeParametrix_originalL2_evolution [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain × negativeSpinors) :
    ∃ σ : ℝ → NegativeSmoothL2 C g,
      ∃ ℓ ρ : positiveTimeDomain → NegativeSmoothL2 C g,
      (∀ t > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ t) y =
        localNegativeParametrixTime d K N p t y) ∧
      (∀ t y, toSection I (riemannianVolumeMeasure I M g) (ℓ t) y =
        rawBundleConnLap g A.negativeCovariantDerivative (localNegativeParametrix d K N (p, t)) y -
          K y (localNegativeParametrix d K N (p, t) y)) ∧
      (∀ t y, toSection I (riemannianVolumeMeasure I M g) (ρ t) y =
        localNegativeParametrixResidual d K N (p, t) y) ∧
      ∀ t : positiveTimeDomain,
        HasDerivAt (fun r => negativeSmoothEmbedding C g (σ r))
          (negativeSmoothEmbedding C g (ℓ t) + negativeSmoothEmbedding C g (ρ t)) (t : ℝ) := by
  obtain ⟨σ, τ, hσ, hτ, hd⟩ := localNegativeParametrix_hasDerivAt_originalL2 d hcov hK N p
  obtain ⟨l, hl, _⟩ := localNegativeParametrix_iterate_smoothL2 d hcov hK N 1
  obtain ⟨f, hf, _⟩ := localNegativeParametrixResidual_iterate_L2_continuous d hcov hK N 0
  let ℓ : positiveTimeDomain → NegativeSmoothL2 C g := fun t => l (p, t)
  let ρ : positiveTimeDomain → NegativeSmoothL2 C g := fun t => f (p, t)
  have hℓ (t : positiveTimeDomain) (y : M) :
      toSection I (riemannianVolumeMeasure I M g) (ℓ t) y =
        rawBundleConnLap g A.negativeCovariantDerivative (localNegativeParametrix d K N (p, t)) y -
          K y (localNegativeParametrix d K N (p, t) y) := by
    simpa only [ℓ, Function.iterate_one] using hl (p, t) y
  have hρ (t : positiveTimeDomain) (y : M) :
      toSection I (riemannianVolumeMeasure I M g) (ρ t) y =
        localNegativeParametrixResidual d K N (p, t) y := by
    simpa only [ρ, Function.iterate_zero, id_eq] using hf (p, t) y
  refine ⟨σ, ℓ, ρ, hσ, hℓ, hρ, ?_⟩
  intro t
  have heq : τ t = ℓ t + ρ t := by
    apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g) (τ t) y =
      toSection I (riemannianVolumeMeasure I M g) (ℓ t) y +
        toSection I (riemannianVolumeMeasure I M g) (ρ t) y
    rw [hτ, hℓ, hρ]
    simp only [localNegativeParametrixResidual]
    abel
  have h := hd t
  rw [heq, (negativeSmoothEmbedding C g).map_add] at h
  exact h

#check @localNegativeParametrix_originalL2_evolution
#print axioms localNegativeParametrix_originalL2_evolution

end IndexTheory.SpinCIndex.ProLocalParametrixEvolutionConsumer
