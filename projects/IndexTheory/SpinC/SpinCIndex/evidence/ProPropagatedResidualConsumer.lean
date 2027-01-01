import SpinCIndex.evidence.ProOriginalResidualGraphConsumer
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
open IndexTheory.SpinCIndex.ProOriginalResidualGraphConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer
namespace IndexTheory.SpinCIndex.ProPropagatedResidualConsumer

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

/-- The ACTUAL residual has a uniform propagated original-fiber bound for
EVERY positive heat time. N=6 supplies a bounded original R² graph vector,
so no singular early-time estimate or interval split is needed for this bound. -/
theorem localPositiveResidual_propagated_uniform [CompactSpace M]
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
    (eval : ∀ x, G →L[ℂ] C.positiveCore.Fiber x)
    (Be : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ Be) :
    ∃ Cb ≥ 0, ∃ ρ : ((d.centerDomain × positiveSpinors) × positiveTimeDomain) → PositiveSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (ρ p) y =
        localPositiveParametrixResidual d K 6 p y) ∧
      ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 →
        ∀ s : positiveTimeDomain, (s : ℝ) ≤ 1 → ∀ τ : ℝ, ∀ hτ : 0 < τ, ∀ x,
        ‖eval x (resolventHeatLift (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
          (energyEigenrate_nonneg inc D h hd) Q 2 τ hτ
          (positiveSmoothEmbedding C g (ρ ((p, ξ), s))))‖ ≤ Cb := by
  obtain ⟨Cb, hCb, _, _, u, v, hu, _, _, _, hr, hb⟩ :=
    localPositiveResidual_originalResolventGraph d hcov hK hKc qGlobal hmatch R hSquare
      inc D core hsource h
  have hR (j : EnergyEigenmode inc D h) :
      energyResolvent inc D h (energyEigenbasis inc D h hc hd j) =
        (((energyEigenrate inc D h j + 1 : ℝ) : ℂ)⁻¹) • energyEigenbasis inc D h hc hd j := by
    exact (energyEigenbasis_apply inc D h hc hd j).trans
      (congrArg (fun a : ℂ => a • energyEigenbasis inc D h hc hd j)
        (energyEigenrate_inv_add_one (𝕜 := ℂ) inc D h j).symm)
  refine ⟨(|Be| * ‖Q‖) * Cb, mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hCb, u, hu, ?_⟩
  intro p hp ξ hξ s hs τ hτ x
  have hn := norm_evaluate_resolventHeatLift_of_graph_input
    (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
    (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hR J hJ Q (eval x) 2 hQ τ hτ
    (positiveSmoothEmbedding C g (u ((p, ξ), s)))
    (positiveSmoothEmbedding C g (v ((p, ξ), s))) (hr ((p, ξ), s))
  exact hn.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right ((hEval x).trans (le_abs_self Be)) (norm_nonneg Q))
    (hb p hp ξ hξ s hs).2 (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)))

#check @localPositiveResidual_propagated_uniform
#print axioms localPositiveResidual_propagated_uniform

/-- The ACTUAL residual has a uniform propagated original-fiber bound for
EVERY positive heat time. N=6 supplies a bounded original R² graph vector,
so no singular early-time estimate or interval split is needed for this bound. -/
theorem localNegativeResidual_propagated_uniform [CompactSpace M]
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
    (eval : ∀ x, G →L[ℂ] C.negativeCore.Fiber x)
    (Be : ℝ) (hEval : ∀ x, ‖eval x‖ ≤ Be) :
    ∃ Cb ≥ 0, ∃ ρ : ((d.centerDomain × negativeSpinors) × positiveTimeDomain) → NegativeSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (ρ p) y =
        localNegativeParametrixResidual d K 6 p y) ∧
      ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 →
        ∀ s : positiveTimeDomain, (s : ℝ) ≤ 1 → ∀ τ : ℝ, ∀ hτ : 0 < τ, ∀ x,
        ‖eval x (resolventHeatLift (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
          (energyEigenrate_nonneg inc D h hd) Q 2 τ hτ
          (negativeSmoothEmbedding C g (ρ ((p, ξ), s))))‖ ≤ Cb := by
  obtain ⟨Cb, hCb, _, _, u, v, hu, _, _, _, hr, hb⟩ :=
    localNegativeResidual_originalResolventGraph d hcov hK hKc qGlobal hmatch R hSquare
      inc D core hsource h
  have hR (j : EnergyEigenmode inc D h) :
      energyResolvent inc D h (energyEigenbasis inc D h hc hd j) =
        (((energyEigenrate inc D h j + 1 : ℝ) : ℂ)⁻¹) • energyEigenbasis inc D h hc hd j := by
    exact (energyEigenbasis_apply inc D h hc hd j).trans
      (congrArg (fun a : ℂ => a • energyEigenbasis inc D h hc hd j)
        (energyEigenrate_inv_add_one (𝕜 := ℂ) inc D h j).symm)
  refine ⟨(|Be| * ‖Q‖) * Cb, mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hCb, u, hu, ?_⟩
  intro p hp ξ hξ s hs τ hτ x
  have hn := norm_evaluate_resolventHeatLift_of_graph_input
    (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
    (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hR J hJ Q (eval x) 2 hQ τ hτ
    (negativeSmoothEmbedding C g (u ((p, ξ), s)))
    (negativeSmoothEmbedding C g (v ((p, ξ), s))) (hr ((p, ξ), s))
  exact hn.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right ((hEval x).trans (le_abs_self Be)) (norm_nonneg Q))
    (hb p hp ξ hξ s hs).2 (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)))

#check @localNegativeResidual_propagated_uniform
#print axioms localNegativeResidual_propagated_uniform

end IndexTheory.SpinCIndex.ProPropagatedResidualConsumer
