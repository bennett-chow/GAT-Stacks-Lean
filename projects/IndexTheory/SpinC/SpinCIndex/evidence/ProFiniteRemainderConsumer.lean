import SpinCIndex.evidence.ProFiniteCurveInitialConsumer
import SpinCIndex.evidence.ProCompletedEvaluationSummabilityConsumer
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
namespace IndexTheory.SpinCIndex.ProFiniteRemainderConsumer
open ProFiniteCurveInitialConsumer ProCompletedKernelConsumer
open ProCompletedEvaluationSummabilityConsumer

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
/-- The SAME completed finite kernel differs from the actual N=6
parametrix by uniform O(T), on compact centers, original source unit vectors
and ALL outputs. Both endpoints, the actual curve/forced derivative and the
propagated residual bound are derived. Only natural original Pro geometric,
energy/core, completed evaluation/norm/continuity and faithful H4 inputs remain
explicit. Heat summability and both endpoints are proved; no smooth spectral
representative, assumed remainder, Fredholm or index input occurs. -/
theorem localPositiveParametrix_six_finiteHeat_remainder [CompactSpace M] [T2Space (TangentBundle I M)]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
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
    (Be : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ Be)
 :
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 →
      ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ x,
      ‖completedSpectralKernel (energyEigenbasis inc D h hc hd)
        (energyEigenrate inc D h) Q 2 eval T x p ((positiveChartCoframe C i p).symm ξ) -
        localPositiveParametrixTime d K 6 (p, ξ) T x‖ ≤ Cb * T := by
  obtain ⟨Cb, hCb, ρ₀, hρ₀, hbound⟩ := localPositiveResidual_propagated_uniform
    d hcov hK hKc qGlobal hmatch R hSquare inc D core hsource h hc hd J hJ Q hQ eval Be hEval
  refine ⟨Cb, hCb, ?_⟩
  intro p hp ξ hξ T hT hT1 x
  obtain ⟨σ, ρ, Φ, hσ, hρ, hΦ, hdΦ⟩ := localPositiveParametrix_originalDuhamel_curve
    d hcov hK 6 qGlobal hmatch R hSquare inc D core hsource h hc hd J hJ Q hQ (p, ξ) T
  have hRes (j : EnergyEigenmode inc D h) :
      energyResolvent inc D h (energyEigenbasis inc D h hc hd j) =
        ((energyEigenrate inc D h j + 1 : ℝ) : ℂ)⁻¹ • energyEigenbasis inc D h hc hd j :=
    (energyEigenbasis_apply inc D h hc hd j).trans
      (congrArg (fun z : ℂ => z • energyEigenbasis inc D h hc hd j)
        (energyEigenrate_inv_add_one inc D h j).symm)
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hs := (summable_heat_of_completed_evaluation (riemannianVolumeMeasure I M g)
    (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
    (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hRes J Q 2 hQ
    eval hi hn 2 (fun y => (C.positiveFiber_finrank y).le) Be hEval).2.2
  have h0 := localPositiveParametrix_finiteCurve_initial d hcov hK 6
    (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
    (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hRes
    J hJ Q hQ lift hlift eval heval hi hn hcont |Be| (abs_nonneg _)
    (fun y => (hEval y).trans (le_abs_self _)) p ξ hT (hs (T/4) (by positivity))
    x σ Φ hσ hΦ
  have h1 := localPositiveParametrix_originalCurve_terminal
    d hcov hK 6 qGlobal hmatch R hSquare inc D core hsource h hc hd J hJ Q hQ
    lift hlift eval heval (p, ξ) T hT σ Φ hσ hΦ x
  have hdf (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (fun r => eval x (Φ r))
      (eval x (resolventHeatLift (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
        (energyEigenrate_nonneg inc D h hd) Q 2 (T-s) (sub_pos.mpr hs.2)
        (positiveSmoothEmbedding C g (ρ ⟨s, hs.1⟩)))) s :=
    ((eval x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hdΦ s hs)
  have hb (s : ℝ) (hs : s ∈ Ioo 0 T) : ‖deriv (fun r => eval x (Φ r)) s‖ ≤ Cb := by
    rw [(hdf s hs).deriv]
    have he : ρ ⟨s, hs.1⟩ = ρ₀ ((p, ξ), ⟨s, hs.1⟩) := by
      apply ContMDiffSection.ext
      intro y
      change toSection I (riemannianVolumeMeasure I M g) (ρ ⟨s, hs.1⟩) y =
        toSection I (riemannianVolumeMeasure I M g) (ρ₀ ((p, ξ), ⟨s, hs.1⟩)) y
      rw [hρ, hρ₀]
    rw [he]
    exact hbound p hp ξ hξ ⟨s, hs.1⟩ (by linarith [hs.2]) (T-s) (sub_pos.mpr hs.2) x
  have he := norm_sub_le_of_deriv_bound_endpoints
    (fun s hs => (hdf s hs).differentiableAt.hasDerivAt) hb hT h0 h1
  rw [norm_sub_rev] at he
  exact he

#check @localPositiveParametrix_six_finiteHeat_remainder
#print axioms localPositiveParametrix_six_finiteHeat_remainder

/-- The SAME completed finite kernel differs from the actual N=6
parametrix by uniform O(T), on compact centers, original source unit vectors
and ALL outputs. Both endpoints, the actual curve/forced derivative and the
propagated residual bound are derived. Only natural original Pro geometric,
energy/core, completed evaluation/norm/continuity and faithful H4 inputs remain
explicit. Heat summability and both endpoints are proved; no smooth spectral
representative, assumed remainder, Fredholm or index input occurs. -/
theorem localNegativeParametrix_six_finiteHeat_remainder [CompactSpace M] [T2Space (TangentBundle I M)]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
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
    (Be : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ Be)
 :
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 →
      ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ x,
      ‖completedSpectralKernel (energyEigenbasis inc D h hc hd)
        (energyEigenrate inc D h) Q 2 eval T x p ((negativeChartCoframe C i p).symm ξ) -
        localNegativeParametrixTime d K 6 (p, ξ) T x‖ ≤ Cb * T := by
  obtain ⟨Cb, hCb, ρ₀, hρ₀, hbound⟩ := localNegativeResidual_propagated_uniform
    d hcov hK hKc qGlobal hmatch R hSquare inc D core hsource h hc hd J hJ Q hQ eval Be hEval
  refine ⟨Cb, hCb, ?_⟩
  intro p hp ξ hξ T hT hT1 x
  obtain ⟨σ, ρ, Φ, hσ, hρ, hΦ, hdΦ⟩ := localNegativeParametrix_originalDuhamel_curve
    d hcov hK 6 qGlobal hmatch R hSquare inc D core hsource h hc hd J hJ Q hQ (p, ξ) T
  have hRes (j : EnergyEigenmode inc D h) :
      energyResolvent inc D h (energyEigenbasis inc D h hc hd j) =
        ((energyEigenrate inc D h j + 1 : ℝ) : ℂ)⁻¹ • energyEigenbasis inc D h hc hd j :=
    (energyEigenbasis_apply inc D h hc hd j).trans
      (congrArg (fun z : ℂ => z • energyEigenbasis inc D h hc hd j)
        (energyEigenrate_inv_add_one inc D h j).symm)
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hs := (summable_heat_of_completed_evaluation (riemannianVolumeMeasure I M g)
    (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
    (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hRes J Q 2 hQ
    eval hi hn 2 (fun y => (C.negativeFiber_finrank y).le) Be hEval).2.2
  have h0 := localNegativeParametrix_finiteCurve_initial d hcov hK 6
    (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
    (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hRes
    J hJ Q hQ lift hlift eval heval hi hn hcont |Be| (abs_nonneg _)
    (fun y => (hEval y).trans (le_abs_self _)) p ξ hT (hs (T/4) (by positivity))
    x σ Φ hσ hΦ
  have h1 := localNegativeParametrix_originalCurve_terminal
    d hcov hK 6 qGlobal hmatch R hSquare inc D core hsource h hc hd J hJ Q hQ
    lift hlift eval heval (p, ξ) T hT σ Φ hσ hΦ x
  have hdf (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (fun r => eval x (Φ r))
      (eval x (resolventHeatLift (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
        (energyEigenrate_nonneg inc D h hd) Q 2 (T-s) (sub_pos.mpr hs.2)
        (negativeSmoothEmbedding C g (ρ ⟨s, hs.1⟩)))) s :=
    ((eval x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hdΦ s hs)
  have hb (s : ℝ) (hs : s ∈ Ioo 0 T) : ‖deriv (fun r => eval x (Φ r)) s‖ ≤ Cb := by
    rw [(hdf s hs).deriv]
    have he : ρ ⟨s, hs.1⟩ = ρ₀ ((p, ξ), ⟨s, hs.1⟩) := by
      apply ContMDiffSection.ext
      intro y
      change toSection I (riemannianVolumeMeasure I M g) (ρ ⟨s, hs.1⟩) y =
        toSection I (riemannianVolumeMeasure I M g) (ρ₀ ((p, ξ), ⟨s, hs.1⟩)) y
      rw [hρ, hρ₀]
    rw [he]
    exact hbound p hp ξ hξ ⟨s, hs.1⟩ (by linarith [hs.2]) (T-s) (sub_pos.mpr hs.2) x
  have he := norm_sub_le_of_deriv_bound_endpoints
    (fun s hs => (hdf s hs).differentiableAt.hasDerivAt) hb hT h0 h1
  rw [norm_sub_rev] at he
  exact he

#check @localNegativeParametrix_six_finiteHeat_remainder
#print axioms localNegativeParametrix_six_finiteHeat_remainder

end IndexTheory.SpinCIndex.ProFiniteRemainderConsumer
