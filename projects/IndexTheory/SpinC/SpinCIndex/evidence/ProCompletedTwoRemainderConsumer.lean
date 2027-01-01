import SpinCIndex.evidence.ProFiniteRemainderConsumer
import SpinCIndex.evidence.ProLocalTruncationConsumer
import SpinCIndex.evidence.ProLocalComplexParametrixConsumer
import SpinCIndex.evidence.ProOriginalDuhamelConsumer
import SpinCIndex.evidence.ProOriginalCurveTerminalConsumer
import SpinCIndex.evidence.ProPropagatedResidualConsumer
import IndexTheory.SpinCIndex.DuhamelRemainder
import SpinCIndex.evidence.ProOriginalParametrixGraphConsumer
import IndexTheory.SpinCIndex.HeatJointContinuity
import IndexTheory.SpinCIndex.EnergyHeatEigenvectors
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
open IndexTheory.SpinCIndex.ProOriginalParametrixGraphConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProOriginalDuhamelConsumer
open IndexTheory.SpinCIndex.ProOriginalCurveTerminalConsumer
open IndexTheory.SpinCIndex.ProPropagatedResidualConsumer
open IndexTheory.SpinCIndex.ProFiniteRemainderConsumer
open IndexTheory.SpinCIndex.ProLocalTruncationConsumer
open IndexTheory.SpinCIndex.ProLocalComplexParametrixConsumer
namespace IndexTheory.SpinCIndex.ProCompletedTwoRemainderConsumer
open ProCompletedKernelConsumer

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


local instance : ∀ y, FiniteDimensional ℂ (C.positiveCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber y
local instance : ∀ y, CompleteSpace (C.positiveCore.Fiber y) :=
  fun y => FiniteDimensional.complete ℂ (C.positiveCore.Fiber y)
local instance : ∀ y, FiniteDimensional ℂ (C.negativeCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber y
local instance : ∀ y, CompleteSpace (C.negativeCore.Fiber y) :=
  fun y => FiniteDimensional.complete ℂ (C.negativeCore.Fiber y)
/-- The SAME completed finite kernel has an operator-norm O(T) remainder
through the actual coefficient a2. The constant precedes center, positive time
and output; the returned complex map is fixed on EVERY original source vector
by the unchanged parametrix and unitary source coframe. -/
theorem localPositiveParametrix_two_finiteHeat_opNorm_remainder [CompactSpace M] [T2Space (TangentBundle I M)]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc)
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
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (J : G →L[ℂ] PositiveL2Space C g) (hJ : Function.Injective J)
    (Q : PositiveL2Space C g →L[ℂ] G) (hQ : J.comp Q = energyResolvent inc D h ^ 2)
    (lift : PositiveSmoothL2 C g →ₗ[ℂ] G)
    (hlift : ∀ s, J (lift s) = positiveSmoothEmbedding C g s)
    (eval : ∀ x, G →L[ℂ] C.positiveCore.Fiber x)
    (heval : ∀ s x, eval x (lift s) = toSection I (riemannianVolumeMeasure I M g) s x)
    (hi : ∀ w, Integrable (fun x => ‖eval x w‖ ^ 2) (riemannianVolumeMeasure I M g))
    (hn : ∀ w, (∫ x, ‖eval x w‖ ^ 2 ∂riemannianVolumeMeasure I M g) = ‖J w‖ ^ 2)
    (hcont : ∀ w, Continuous (fun x => TotalSpace.mk' positiveSpinors x (eval x w)))
    (Be : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ Be) :
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ x,
      ∃ U : C.positiveCore.Fiber p →L[ℂ] C.positiveCore.Fiber x,
        (∀ η, U η = localPositiveParametrixTime d (fun y => (K y).restrictScalars ℝ)
          2 (p, positiveChartCoframe C i p η) T x) ∧
        ‖completedSpectralKernel (energyEigenbasis inc D h hc hd)
          (energyEigenrate inc D h) Q 2 eval T x p - U‖ ≤ Cb * T := by
  obtain ⟨Ck, hCk, hk⟩ := localPositiveParametrix_six_finiteHeat_remainder
    d hcov hK hKc qGlobal hmatch R hSquare inc D core hsource h hc hd
    J hJ Q hQ lift hlift eval heval hi hn hcont Be hEval
  obtain ⟨Ct, hCt, ht⟩ := localPositiveParametrix_six_sub_two_bound d hcov hK hKc
  refine ⟨Ck + Ct, add_nonneg hCk hCt, ?_⟩
  intro p hp T hT hT1 x
  obtain ⟨U, hU⟩ := exists_localPositiveParametrix_originalComplexMap d hcov hK p 2 T x
  refine ⟨U, hU, ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_⟩
  intro η hη
  have hunit : ‖positiveChartCoframe C i p η‖ ≤ 1 := by
    simpa only [(positiveChartCoframe C i p).norm_map, hη] using (le_refl (1 : ℝ))
  have hk' := hk p hp (positiveChartCoframe C i p η) hunit T hT hT1 x
  have ht' := ht p hp (positiveChartCoframe C i p η) hunit T hT hT1 x
  simp only [sub_apply, hU]
  simpa only [(positiveChartCoframe C i p).symm_apply_apply, add_mul] using
    (norm_sub_le_norm_sub_add_norm_sub _
      (localPositiveParametrixTime d (fun y => (K y).restrictScalars ℝ)
        6 (p, positiveChartCoframe C i p η) T x) _).trans (add_le_add hk' ht')

#check @localPositiveParametrix_two_finiteHeat_opNorm_remainder
#print axioms localPositiveParametrix_two_finiteHeat_opNorm_remainder

/-- The SAME completed finite kernel has an operator-norm O(T) remainder
through the actual coefficient a2. The constant precedes center, positive time
and output; the returned complex map is fixed on EVERY original source vector
by the unchanged parametrix and unitary source coframe. -/
theorem localNegativeParametrix_two_finiteHeat_opNorm_remainder [CompactSpace M] [T2Space (TangentBundle I M)]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc)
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
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (J : G →L[ℂ] NegativeL2Space C g) (hJ : Function.Injective J)
    (Q : NegativeL2Space C g →L[ℂ] G) (hQ : J.comp Q = energyResolvent inc D h ^ 2)
    (lift : NegativeSmoothL2 C g →ₗ[ℂ] G)
    (hlift : ∀ s, J (lift s) = negativeSmoothEmbedding C g s)
    (eval : ∀ x, G →L[ℂ] C.negativeCore.Fiber x)
    (heval : ∀ s x, eval x (lift s) = toSection I (riemannianVolumeMeasure I M g) s x)
    (hi : ∀ w, Integrable (fun x => ‖eval x w‖ ^ 2) (riemannianVolumeMeasure I M g))
    (hn : ∀ w, (∫ x, ‖eval x w‖ ^ 2 ∂riemannianVolumeMeasure I M g) = ‖J w‖ ^ 2)
    (hcont : ∀ w, Continuous (fun x => TotalSpace.mk' negativeSpinors x (eval x w)))
    (Be : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ Be) :
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ x,
      ∃ U : C.negativeCore.Fiber p →L[ℂ] C.negativeCore.Fiber x,
        (∀ η, U η = localNegativeParametrixTime d (fun y => (K y).restrictScalars ℝ)
          2 (p, negativeChartCoframe C i p η) T x) ∧
        ‖completedSpectralKernel (energyEigenbasis inc D h hc hd)
          (energyEigenrate inc D h) Q 2 eval T x p - U‖ ≤ Cb * T := by
  obtain ⟨Ck, hCk, hk⟩ := localNegativeParametrix_six_finiteHeat_remainder
    d hcov hK hKc qGlobal hmatch R hSquare inc D core hsource h hc hd
    J hJ Q hQ lift hlift eval heval hi hn hcont Be hEval
  obtain ⟨Ct, hCt, ht⟩ := localNegativeParametrix_six_sub_two_bound d hcov hK hKc
  refine ⟨Ck + Ct, add_nonneg hCk hCt, ?_⟩
  intro p hp T hT hT1 x
  obtain ⟨U, hU⟩ := exists_localNegativeParametrix_originalComplexMap d hcov hK p 2 T x
  refine ⟨U, hU, ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_⟩
  intro η hη
  have hunit : ‖negativeChartCoframe C i p η‖ ≤ 1 := by
    simpa only [(negativeChartCoframe C i p).norm_map, hη] using (le_refl (1 : ℝ))
  have hk' := hk p hp (negativeChartCoframe C i p η) hunit T hT hT1 x
  have ht' := ht p hp (negativeChartCoframe C i p η) hunit T hT hT1 x
  simp only [sub_apply, hU]
  simpa only [(negativeChartCoframe C i p).symm_apply_apply, add_mul] using
    (norm_sub_le_norm_sub_add_norm_sub _
      (localNegativeParametrixTime d (fun y => (K y).restrictScalars ℝ)
        6 (p, negativeChartCoframe C i p η) T x) _).trans (add_le_add hk' ht')

#check @localNegativeParametrix_two_finiteHeat_opNorm_remainder
#print axioms localNegativeParametrix_two_finiteHeat_opNorm_remainder

end IndexTheory.SpinCIndex.ProCompletedTwoRemainderConsumer
