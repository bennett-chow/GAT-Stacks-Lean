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
namespace IndexTheory.SpinCIndex.ProOriginalTerminalConsumer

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

/-- The terminal heat limit of the ACTUAL local parametrix in the original
fiber, along any convergent positive-time parameter path. Natural Pro original
energy/core/square and faithful H4 realization inputs are explicit. The graph
identity and continuity are derived; no endpoint hypothesis or L2 evaluation is
supplied. No weak eigenvector regularity or heat summability is needed here. -/
theorem localPositiveParametrix_originalHeat_terminal [CompactSpace M]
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
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖inc v‖^2 + ‖D v‖^2)
    (hc : IsCompactOperator inc) (hd : DenseRange inc)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (J : G →L[ℂ] PositiveL2Space C g) (hJ : Function.Injective J)
    (Q : PositiveL2Space C g →L[ℂ] G) (hQ : J.comp Q = energyResolvent inc D h ^ 2)
    (lift : PositiveSmoothL2 C g →ₗ[ℂ] G)
    (hlift : ∀ s, J (lift s) = positiveSmoothEmbedding C g s)
    (eval : ∀ x, G →L[ℂ] C.positiveCore.Fiber x)
    (heval : ∀ s x, eval x (lift s) = toSection I (riemannianVolumeMeasure I M g) s x)
    {α : Type*} (l : Filter α)
    (z : α → ((d.centerDomain × positiveSpinors) × positiveTimeDomain))
    (z₀ : ((d.centerDomain × positiveSpinors) × positiveTimeDomain))
    (hz : Tendsto z l (𝓝 z₀)) (τ : α → ℝ) (hτ : ∀ a, 0 < τ a)
    (hτ0 : Tendsto τ l (𝓝 0)) :
    ∃ u : ((d.centerDomain × positiveSpinors) × positiveTimeDomain) → PositiveSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (u p) y =
        localPositiveParametrix d K N p y) ∧
      ∀ x, Tendsto (fun a => eval x (resolventHeatLift
        (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
        (energyEigenrate_nonneg inc D h hd) Q 2 (τ a) (hτ a)
        (positiveSmoothEmbedding C g (u (z a)))))
        l (𝓝 (localPositiveParametrix d K N z₀ x)) := by
  obtain ⟨u, v, hu, _, _, hvc, hr⟩ :=
    localPositiveParametrix_originalResolventGraph d hcov hK N qGlobal hmatch R hSquare inc D core hsource h
  have hR (j : EnergyEigenmode inc D h) :
      energyResolvent inc D h (energyEigenbasis inc D h hc hd j) =
        (((energyEigenrate inc D h j + 1 : ℝ) : ℂ)⁻¹) • energyEigenbasis inc D h hc hd j := by
    exact (energyEigenbasis_apply inc D h hc hd j).trans
      (congrArg (fun a : ℂ => a • energyEigenbasis inc D h hc hd j)
        (energyEigenrate_inv_add_one (𝕜 := ℂ) inc D h j).symm)
  have hlim := resolventHeatLift_tendsto_zero_of_graph_input
    (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
    (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hR J hJ Q 2 hQ
    τ hτ hτ0 (fun a => positiveSmoothEmbedding C g (u (z a)))
    (fun a => positiveSmoothEmbedding C g (v (z a))) (positiveSmoothEmbedding C g (v z₀))
    (fun a => hr (z a)) ((hvc.tendsto z₀).comp hz)
  have hQv : Q (positiveSmoothEmbedding C g (v z₀)) = lift (u z₀) := by
    apply hJ
    rw [← ContinuousLinearMap.comp_apply, hQ, hr, hlift]
  rw [hQv] at hlim
  refine ⟨u, hu, ?_⟩
  intro x
  have he := (eval x).continuous.continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def, heval, hu] using he

#check @localPositiveParametrix_originalHeat_terminal
#print axioms localPositiveParametrix_originalHeat_terminal

/-- The terminal heat limit of the ACTUAL local parametrix in the original
fiber, along any convergent positive-time parameter path. Natural Pro original
energy/core/square and faithful H4 realization inputs are explicit. The graph
identity and continuity are derived; no endpoint hypothesis or L2 evaluation is
supplied. No weak eigenvector regularity or heat summability is needed here. -/
theorem localNegativeParametrix_originalHeat_terminal [CompactSpace M]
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
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖inc v‖^2 + ‖D v‖^2)
    (hc : IsCompactOperator inc) (hd : DenseRange inc)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (J : G →L[ℂ] NegativeL2Space C g) (hJ : Function.Injective J)
    (Q : NegativeL2Space C g →L[ℂ] G) (hQ : J.comp Q = energyResolvent inc D h ^ 2)
    (lift : NegativeSmoothL2 C g →ₗ[ℂ] G)
    (hlift : ∀ s, J (lift s) = negativeSmoothEmbedding C g s)
    (eval : ∀ x, G →L[ℂ] C.negativeCore.Fiber x)
    (heval : ∀ s x, eval x (lift s) = toSection I (riemannianVolumeMeasure I M g) s x)
    {α : Type*} (l : Filter α)
    (z : α → ((d.centerDomain × negativeSpinors) × positiveTimeDomain))
    (z₀ : ((d.centerDomain × negativeSpinors) × positiveTimeDomain))
    (hz : Tendsto z l (𝓝 z₀)) (τ : α → ℝ) (hτ : ∀ a, 0 < τ a)
    (hτ0 : Tendsto τ l (𝓝 0)) :
    ∃ u : ((d.centerDomain × negativeSpinors) × positiveTimeDomain) → NegativeSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (u p) y =
        localNegativeParametrix d K N p y) ∧
      ∀ x, Tendsto (fun a => eval x (resolventHeatLift
        (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
        (energyEigenrate_nonneg inc D h hd) Q 2 (τ a) (hτ a)
        (negativeSmoothEmbedding C g (u (z a)))))
        l (𝓝 (localNegativeParametrix d K N z₀ x)) := by
  obtain ⟨u, v, hu, _, _, hvc, hr⟩ :=
    localNegativeParametrix_originalResolventGraph d hcov hK N qGlobal hmatch R hSquare inc D core hsource h
  have hR (j : EnergyEigenmode inc D h) :
      energyResolvent inc D h (energyEigenbasis inc D h hc hd j) =
        (((energyEigenrate inc D h j + 1 : ℝ) : ℂ)⁻¹) • energyEigenbasis inc D h hc hd j := by
    exact (energyEigenbasis_apply inc D h hc hd j).trans
      (congrArg (fun a : ℂ => a • energyEigenbasis inc D h hc hd j)
        (energyEigenrate_inv_add_one (𝕜 := ℂ) inc D h j).symm)
  have hlim := resolventHeatLift_tendsto_zero_of_graph_input
    (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
    (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hR J hJ Q 2 hQ
    τ hτ hτ0 (fun a => negativeSmoothEmbedding C g (u (z a)))
    (fun a => negativeSmoothEmbedding C g (v (z a))) (negativeSmoothEmbedding C g (v z₀))
    (fun a => hr (z a)) ((hvc.tendsto z₀).comp hz)
  have hQv : Q (negativeSmoothEmbedding C g (v z₀)) = lift (u z₀) := by
    apply hJ
    rw [← ContinuousLinearMap.comp_apply, hQ, hr, hlift]
  rw [hQv] at hlim
  refine ⟨u, hu, ?_⟩
  intro x
  have he := (eval x).continuous.continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def, heval, hu] using he

#check @localNegativeParametrix_originalHeat_terminal
#print axioms localNegativeParametrix_originalHeat_terminal

end IndexTheory.SpinCIndex.ProOriginalTerminalConsumer
