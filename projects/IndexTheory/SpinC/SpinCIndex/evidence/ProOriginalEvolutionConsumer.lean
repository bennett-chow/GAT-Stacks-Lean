import SpinCIndex.evidence.ProLocalParametrixEvolutionConsumer
import SpinCIndex.evidence.ProRawDiracSquareConsumer
noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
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
open IndexTheory.SpinCIndex.ProJointL2ContinuityConsumer
open IndexTheory.SpinCIndex.ProRawDiracSquareConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixEvolutionConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
namespace IndexTheory.SpinCIndex.ProOriginalEvolutionConsumer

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

/-- The ACTUAL parametrix satisfies its forced equation for the SAME original
complex smooth Dirac square. The independently defined residual is unchanged;
the natural global Weitzenboeck comparison is the only new geometric input. -/
theorem localPositiveParametrix_originalDirac_evolution [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N : ℕ)
    (qGlobal : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g qGlobal) (R : SpinCFrameRegularity4 A g qGlobal)
    (hSquare : ∀ s : PositiveSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracMinus A g qGlobal hmatch R (smoothBundleDiracPlus A g qGlobal hmatch R s)) y =
      -(rawBundleConnLap g A.positiveCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    (p : d.centerDomain × positiveSpinors) :
    ∃ σ : ℝ → PositiveSmoothL2 C g, ∃ ρ : positiveTimeDomain → PositiveSmoothL2 C g,
      (∀ t > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ t) y =
        localPositiveParametrixTime d K N p t y) ∧
      (∀ t y, toSection I (riemannianVolumeMeasure I M g) (ρ t) y =
        localPositiveParametrixResidual d K N (p, t) y) ∧
      ∀ t : positiveTimeDomain,
        HasDerivAt (fun r => positiveSmoothEmbedding C g (σ r))
          (positiveSmoothEmbedding C g (ρ t) - positiveSmoothEmbedding C g
            (smoothBundleDiracMinus A g qGlobal hmatch R
              (smoothBundleDiracPlus A g qGlobal hmatch R (σ t)))) (t : ℝ) := by
  obtain ⟨σ, ℓ, ρ, hσ, hℓ, hρ, hderiv⟩ := localPositiveParametrix_originalL2_evolution d hcov hK N p
  refine ⟨σ, ρ, hσ, hρ, ?_⟩
  intro t
  have hσt : toSection I (riemannianVolumeMeasure I M g) (σ t) =
      localPositiveParametrix d K N (p, t) := by
    funext y
    rw [hσ t t.property y, localPositiveParametrixTime_eq d K N p t]
  have hsquare : smoothBundleDiracMinus A g qGlobal hmatch R
      (smoothBundleDiracPlus A g qGlobal hmatch R (σ t)) = -ℓ t := by
    apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g)
      (smoothBundleDiracMinus A g qGlobal hmatch R
        (smoothBundleDiracPlus A g qGlobal hmatch R (σ t))) y =
      -toSection I (riemannianVolumeMeasure I M g) (ℓ t) y
    rw [hSquare, hℓ, hσt]
  rw [hsquare, (positiveSmoothEmbedding C g).map_neg, sub_neg_eq_add, add_comm]
  exact hderiv t

#check @localPositiveParametrix_originalDirac_evolution
#print axioms localPositiveParametrix_originalDirac_evolution

/-- The ACTUAL parametrix satisfies its forced equation for the SAME original
complex smooth Dirac square. The independently defined residual is unchanged;
the natural global Weitzenboeck comparison is the only new geometric input. -/
theorem localNegativeParametrix_originalDirac_evolution [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N : ℕ)
    (qGlobal : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g qGlobal) (R : SpinCFrameRegularity4 A g qGlobal)
    (hSquare : ∀ s : NegativeSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracPlus A g qGlobal hmatch R (smoothBundleDiracMinus A g qGlobal hmatch R s)) y =
      -(rawBundleConnLap g A.negativeCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    (p : d.centerDomain × negativeSpinors) :
    ∃ σ : ℝ → NegativeSmoothL2 C g, ∃ ρ : positiveTimeDomain → NegativeSmoothL2 C g,
      (∀ t > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ t) y =
        localNegativeParametrixTime d K N p t y) ∧
      (∀ t y, toSection I (riemannianVolumeMeasure I M g) (ρ t) y =
        localNegativeParametrixResidual d K N (p, t) y) ∧
      ∀ t : positiveTimeDomain,
        HasDerivAt (fun r => negativeSmoothEmbedding C g (σ r))
          (negativeSmoothEmbedding C g (ρ t) - negativeSmoothEmbedding C g
            (smoothBundleDiracPlus A g qGlobal hmatch R
              (smoothBundleDiracMinus A g qGlobal hmatch R (σ t)))) (t : ℝ) := by
  obtain ⟨σ, ℓ, ρ, hσ, hℓ, hρ, hderiv⟩ := localNegativeParametrix_originalL2_evolution d hcov hK N p
  refine ⟨σ, ρ, hσ, hρ, ?_⟩
  intro t
  have hσt : toSection I (riemannianVolumeMeasure I M g) (σ t) =
      localNegativeParametrix d K N (p, t) := by
    funext y
    rw [hσ t t.property y, localNegativeParametrixTime_eq d K N p t]
  have hsquare : smoothBundleDiracPlus A g qGlobal hmatch R
      (smoothBundleDiracMinus A g qGlobal hmatch R (σ t)) = -ℓ t := by
    apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g)
      (smoothBundleDiracPlus A g qGlobal hmatch R
        (smoothBundleDiracMinus A g qGlobal hmatch R (σ t))) y =
      -toSection I (riemannianVolumeMeasure I M g) (ℓ t) y
    rw [hSquare, hℓ, hσt]
  rw [hsquare, (negativeSmoothEmbedding C g).map_neg, sub_neg_eq_add, add_comm]
  exact hderiv t

#check @localNegativeParametrix_originalDirac_evolution
#print axioms localNegativeParametrix_originalDirac_evolution

end IndexTheory.SpinCIndex.ProOriginalEvolutionConsumer
