import SpinCIndex.evidence.ProCompletedTwoRemainderConsumer
import SpinCIndex.evidence.ProFiniteLocalFamilyConsumer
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
namespace IndexTheory.SpinCIndex.ProCompletedFamilyRemainderConsumer
open ProCompletedKernelConsumer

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
/-- On ONE supplied actual finite local family, the completed finite
kernel has a uniform through-a2 operator-norm error at ALL outputs. The same
original source-value equation fixes the parametrix map on every vector.
The nonnegative constant precedes the family member, center, time and output;
empty finite families need no additional hypothesis. -/
theorem finitePositiveCompletedHeat_two_opNorm_remainder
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
    (Be : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ Be)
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
          (energyEigenrate inc D h) Q 2 eval T x p - U‖ ≤ Cb * T := by
  classical
  have hcompact (c : M) : IsCompact ((Subtype.val : (data c).centerDomain → M) ⁻¹' closure (Vcenter c)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' (hV c).2
      (fun x hx => ⟨⟨x, (hV c).1 hx⟩, rfl⟩)
  choose Cb hCb hb using fun c : M => localPositiveParametrix_two_finiteHeat_opNorm_remainder
    (data c) hcov hK (hcompact c) qGlobal hmatch R hSquare inc D core hsource h hc hd
    J hJ Q hQ lift hlift eval heval hi hn hcont Be hEval
  refine ⟨∑ c ∈ centers, Cb c, Finset.sum_nonneg (fun c _ => hCb c), ?_⟩
  intro c hc p hp T hT hT1 x
  obtain ⟨U, hU, hu⟩ := hb c p hp T hT hT1 x
  refine ⟨U, hU, hu.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun a _ => hCb a) hc) hT.le

#check @finitePositiveCompletedHeat_two_opNorm_remainder
#print axioms finitePositiveCompletedHeat_two_opNorm_remainder

/-- On ONE supplied actual finite local family, the completed finite
kernel has a uniform through-a2 operator-norm error at ALL outputs. The same
original source-value equation fixes the parametrix map on every vector.
The nonnegative constant precedes the family member, center, time and output;
empty finite families need no additional hypothesis. -/
theorem finiteNegativeCompletedHeat_two_opNorm_remainder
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
    (Be : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ Be)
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
          (energyEigenrate inc D h) Q 2 eval T x p - U‖ ≤ Cb * T := by
  classical
  have hcompact (c : M) : IsCompact ((Subtype.val : (data c).centerDomain → M) ⁻¹' closure (Vcenter c)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' (hV c).2
      (fun x hx => ⟨⟨x, (hV c).1 hx⟩, rfl⟩)
  choose Cb hCb hb using fun c : M => localNegativeParametrix_two_finiteHeat_opNorm_remainder
    (data c) hcov hK (hcompact c) qGlobal hmatch R hSquare inc D core hsource h hc hd
    J hJ Q hQ lift hlift eval heval hi hn hcont Be hEval
  refine ⟨∑ c ∈ centers, Cb c, Finset.sum_nonneg (fun c _ => hCb c), ?_⟩
  intro c hc p hp T hT hT1 x
  obtain ⟨U, hU, hu⟩ := hb c p hp T hT hT1 x
  refine ⟨U, hU, hu.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun a _ => hCb a) hc) hT.le

#check @finiteNegativeCompletedHeat_two_opNorm_remainder
#print axioms finiteNegativeCompletedHeat_two_opNorm_remainder

end IndexTheory.SpinCIndex.ProCompletedFamilyRemainderConsumer
