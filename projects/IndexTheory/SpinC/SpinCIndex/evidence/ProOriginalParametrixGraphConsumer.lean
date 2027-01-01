import SpinCIndex.evidence.ProRawParametrixGraphConsumer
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
open IndexTheory.SpinCIndex.ProRawParametrixGraphConsumer
open IndexTheory.SpinCIndex.ProRawDiracSquareConsumer
namespace IndexTheory.SpinCIndex.ProOriginalParametrixGraphConsumer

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

/-- Actual parametrix columns and their raw graph polynomials are jointly
continuous in the ORIGINAL Hilbert completion; the SAME energy resolvent squared
maps the latter to the former. Only the natural original Green/core/coercivity
and global Dirac-square identification are supplied, never this graph identity. -/
theorem localPositiveParametrix_originalResolventGraph [CompactSpace M]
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
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] PositiveL2Space C g) (D : V →L[ℂ] NegativeL2Space C g)
    (core : SmoothEnergyCore (E := PositiveSmoothL2 C g) (E' := NegativeSmoothL2 C g)
      inc D
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g qGlobal hmatch R)
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g qGlobal hmatch R))
    (hsource : core.sourceEmbedding = positiveSmoothEmbedding C g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖inc v‖^2 + ‖D v‖^2) :
    let L := fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x)
    ∃ u v : ((d.centerDomain × positiveSpinors) × positiveTimeDomain) → PositiveSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (u p) y =
        localPositiveParametrix d K N p y) ∧
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (v p) y =
        localPositiveParametrix d K N p y - (2 : ℝ) • L (localPositiveParametrix d K N p) y +
          ((L^[2]) (localPositiveParametrix d K N p)) y) ∧
      Continuous (fun p => positiveSmoothEmbedding C g (u p)) ∧
      Continuous (fun p => positiveSmoothEmbedding C g (v p)) ∧
      ∀ p, (energyResolvent inc D h ^ 2) (positiveSmoothEmbedding C g (v p)) =
        positiveSmoothEmbedding C g (u p) := by
  choose s hs hc using fun j : ℕ => localPositiveParametrix_iterate_L2_continuous d hcov hK N j
  obtain ⟨v, hv, hvc⟩ := localPositiveParametrix_rawGraphPolynomial d hcov hK N
  have hs0 p : toSection I (riemannianVolumeMeasure I M g) (s 0 p) =
      localPositiveParametrix d K N p := funext (hs 0 p)
  have hs1 p : toSection I (riemannianVolumeMeasure I M g) (s 1 p) =
      fun x => rawBundleConnLap g A.positiveCovariantDerivative (localPositiveParametrix d K N p) x -
        K x (localPositiveParametrix d K N p x) := funext (hs 1 p)
  refine ⟨s 0, v, hs 0, hv, hc 0, hvc, ?_⟩
  intro p
  have he : v p = s 0 p - (2 : ℂ) • s 1 p + s 2 p := by
    apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g) (v p) y =
      toSection I (riemannianVolumeMeasure I M g) (s 0 p) y -
      (2 : ℂ) • toSection I (riemannianVolumeMeasure I M g) (s 1 p) y +
      toSection I (riemannianVolumeMeasure I M g) (s 2 p) y
    rw [hv, hs, hs, hs]
    simp only [Function.iterate_zero, Function.iterate_one, id_eq]
    norm_cast
  rw [he]
  apply originalPositive_resolventSquared_rawIterates A g qGlobal hmatch R K hSquare
    (s 0 p) (s 1 p) (s 2 p) ?_ ?_ inc D core hsource h
  · intro y
    rw [hs0]
    exact hs 1 p y
  · intro y
    rw [hs1]
    exact hs 2 p y
#check @localPositiveParametrix_originalResolventGraph
#print axioms localPositiveParametrix_originalResolventGraph

/-- Actual parametrix columns and their raw graph polynomials are jointly
continuous in the ORIGINAL Hilbert completion; the SAME energy resolvent squared
maps the latter to the former. Only the natural original Green/core/coercivity
and global Dirac-square identification are supplied, never this graph identity. -/
theorem localNegativeParametrix_originalResolventGraph [CompactSpace M]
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
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] NegativeL2Space C g) (D : V →L[ℂ] PositiveL2Space C g)
    (core : SmoothEnergyCore (E := NegativeSmoothL2 C g) (E' := PositiveSmoothL2 C g)
      inc D
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g qGlobal hmatch R)
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g qGlobal hmatch R))
    (hsource : core.sourceEmbedding = negativeSmoothEmbedding C g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖inc v‖^2 + ‖D v‖^2) :
    let L := fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x)
    ∃ u v : ((d.centerDomain × negativeSpinors) × positiveTimeDomain) → NegativeSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (u p) y =
        localNegativeParametrix d K N p y) ∧
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (v p) y =
        localNegativeParametrix d K N p y - (2 : ℝ) • L (localNegativeParametrix d K N p) y +
          ((L^[2]) (localNegativeParametrix d K N p)) y) ∧
      Continuous (fun p => negativeSmoothEmbedding C g (u p)) ∧
      Continuous (fun p => negativeSmoothEmbedding C g (v p)) ∧
      ∀ p, (energyResolvent inc D h ^ 2) (negativeSmoothEmbedding C g (v p)) =
        negativeSmoothEmbedding C g (u p) := by
  choose s hs hc using fun j : ℕ => localNegativeParametrix_iterate_L2_continuous d hcov hK N j
  obtain ⟨v, hv, hvc⟩ := localNegativeParametrix_rawGraphPolynomial d hcov hK N
  have hs0 p : toSection I (riemannianVolumeMeasure I M g) (s 0 p) =
      localNegativeParametrix d K N p := funext (hs 0 p)
  have hs1 p : toSection I (riemannianVolumeMeasure I M g) (s 1 p) =
      fun x => rawBundleConnLap g A.negativeCovariantDerivative (localNegativeParametrix d K N p) x -
        K x (localNegativeParametrix d K N p x) := funext (hs 1 p)
  refine ⟨s 0, v, hs 0, hv, hc 0, hvc, ?_⟩
  intro p
  have he : v p = s 0 p - (2 : ℂ) • s 1 p + s 2 p := by
    apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g) (v p) y =
      toSection I (riemannianVolumeMeasure I M g) (s 0 p) y -
      (2 : ℂ) • toSection I (riemannianVolumeMeasure I M g) (s 1 p) y +
      toSection I (riemannianVolumeMeasure I M g) (s 2 p) y
    rw [hv, hs, hs, hs]
    simp only [Function.iterate_zero, Function.iterate_one, id_eq]
    norm_cast
  rw [he]
  apply originalNegative_resolventSquared_rawIterates A g qGlobal hmatch R K hSquare
    (s 0 p) (s 1 p) (s 2 p) ?_ ?_ inc D core hsource h
  · intro y
    rw [hs0]
    exact hs 1 p y
  · intro y
    rw [hs1]
    exact hs 2 p y
#check @localNegativeParametrix_originalResolventGraph
#print axioms localNegativeParametrix_originalResolventGraph

end IndexTheory.SpinCIndex.ProOriginalParametrixGraphConsumer
