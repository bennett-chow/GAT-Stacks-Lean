import SpinCIndex.evidence.ProLocalGaussianSmoothConsumer
import SpinCIndex.evidence.ProLocalParametrixConsumer
import SpinCIndex.evidence.ProLocalParametrixTimeConsumer
import SpinCIndex.evidence.ProLocalParametrixDerivativeConsumer
import SpinCIndex.evidence.ProOpenTimeL2Consumer

/-! The actual finite parametrix has its proved ORIGINAL-Hilbert derivative.

The real-time curve has the exact parametrix values for positive time. Its
extension elsewhere is immaterial; the derivative is proved at each positive
time from the genuine fixed-fiber formula and compact joint regularity. -/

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
open IndexTheory.SpinCIndex.ProOpenTimeL2Consumer
namespace IndexTheory.SpinCIndex.ProLocalParametrixL2DerivativeConsumer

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

/-- Construct actual original smooth-L2 parametrix and derivative curves.
Their positive-time values and ORIGINAL completed-Hilbert derivative are exact.
No original-square or H4/graph equation is assumed or concluded here. -/
theorem localPositiveParametrix_hasDerivAt_originalL2 [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain × positiveSpinors) :
    ∃ σ : ℝ → PositiveSmoothL2 C g, ∃ τ : positiveTimeDomain → PositiveSmoothL2 C g,
      (∀ r > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ r) y =
        localPositiveParametrixTime d K N p r y) ∧
      (∀ r y, toSection I (riemannianVolumeMeasure I M g) (τ r) y =
        localPositiveParametrixTimeDerivative d K N p r y) ∧
      ∀ r : positiveTimeDomain,
        HasDerivAt (fun t => positiveSmoothEmbedding C g (σ t))
          (positiveSmoothEmbedding C g (τ r)) (r : ℝ) := by
  classical
  obtain ⟨s, hs, _⟩ := localPositiveParametrix_iterate_smoothL2 d hcov hK N 0
  obtain ⟨a, ha, _⟩ := localPositiveParametrixTimeDerivative_L2_continuous d hcov hK N
  let σ : ℝ → PositiveSmoothL2 C g := fun r => if hr : 0 < r then s (p, ⟨r, hr⟩) else 0
  let τ : positiveTimeDomain → PositiveSmoothL2 C g := fun r => a (p, r)
  have hσ : ∀ r > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ r) y =
      localPositiveParametrixTime d K N p r y := by
    intro r hr y
    simpa only [σ, dite_eq_left hr, Function.iterate_zero, id_eq,
      ← localPositiveParametrixTime_eq] using hs (p, ⟨r, hr⟩) y
  refine ⟨σ, τ, hσ, fun r y => ha (p, r) y, ?_⟩
  apply originalPositiveSmoothL2_hasDerivAt_of_open_time C g positiveTimeDomain σ τ
  · have hcomp : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : positiveTimeDomain × M =>
          (⟨z.2, localPositiveParametrixTimeDerivative d K N p z.1 z.2⟩ :
            TotalSpace positiveSpinors C.positiveCore.Fiber)) :=
      (localPositiveParametrixTimeDerivative_smooth d hcov hK N).comp
        ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
    simpa only [τ, ha] using hcomp
  · intro r y
    change HasDerivAt _ (toSection I (riemannianVolumeMeasure I M g) (a (p, r)) y) _
    rw [ha]
    apply (localPositiveParametrixTime_hasDerivAt d K N p y r.property).congr_of_eventuallyEq
    exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds r.property) (fun t ht => hσ t ht y)

#check @localPositiveParametrix_hasDerivAt_originalL2
#print axioms localPositiveParametrix_hasDerivAt_originalL2

/-- Construct actual original smooth-L2 parametrix and derivative curves.
Their positive-time values and ORIGINAL completed-Hilbert derivative are exact.
No original-square or H4/graph equation is assumed or concluded here. -/
theorem localNegativeParametrix_hasDerivAt_originalL2 [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain × negativeSpinors) :
    ∃ σ : ℝ → NegativeSmoothL2 C g, ∃ τ : positiveTimeDomain → NegativeSmoothL2 C g,
      (∀ r > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ r) y =
        localNegativeParametrixTime d K N p r y) ∧
      (∀ r y, toSection I (riemannianVolumeMeasure I M g) (τ r) y =
        localNegativeParametrixTimeDerivative d K N p r y) ∧
      ∀ r : positiveTimeDomain,
        HasDerivAt (fun t => negativeSmoothEmbedding C g (σ t))
          (negativeSmoothEmbedding C g (τ r)) (r : ℝ) := by
  classical
  obtain ⟨s, hs, _⟩ := localNegativeParametrix_iterate_smoothL2 d hcov hK N 0
  obtain ⟨a, ha, _⟩ := localNegativeParametrixTimeDerivative_L2_continuous d hcov hK N
  let σ : ℝ → NegativeSmoothL2 C g := fun r => if hr : 0 < r then s (p, ⟨r, hr⟩) else 0
  let τ : positiveTimeDomain → NegativeSmoothL2 C g := fun r => a (p, r)
  have hσ : ∀ r > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ r) y =
      localNegativeParametrixTime d K N p r y := by
    intro r hr y
    simpa only [σ, dite_eq_left hr, Function.iterate_zero, id_eq,
      ← localNegativeParametrixTime_eq] using hs (p, ⟨r, hr⟩) y
  refine ⟨σ, τ, hσ, fun r y => ha (p, r) y, ?_⟩
  apply originalNegativeSmoothL2_hasDerivAt_of_open_time C g positiveTimeDomain σ τ
  · have hcomp : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : positiveTimeDomain × M =>
          (⟨z.2, localNegativeParametrixTimeDerivative d K N p z.1 z.2⟩ :
            TotalSpace negativeSpinors C.negativeCore.Fiber)) :=
      (localNegativeParametrixTimeDerivative_smooth d hcov hK N).comp
        ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
    simpa only [τ, ha] using hcomp
  · intro r y
    change HasDerivAt _ (toSection I (riemannianVolumeMeasure I M g) (a (p, r)) y) _
    rw [ha]
    apply (localNegativeParametrixTime_hasDerivAt d K N p y r.property).congr_of_eventuallyEq
    exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds r.property) (fun t ht => hσ t ht y)

#check @localNegativeParametrix_hasDerivAt_originalL2
#print axioms localNegativeParametrix_hasDerivAt_originalL2

end IndexTheory.SpinCIndex.ProLocalParametrixL2DerivativeConsumer
