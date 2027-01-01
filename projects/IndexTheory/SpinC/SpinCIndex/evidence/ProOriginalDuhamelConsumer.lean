import SpinCIndex.evidence.ProOriginalEvolutionConsumer
import IndexTheory.SpinCIndex.LiftedHeatDuhamel
import IndexTheory.SpinCIndex.EnergyGenerator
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
open IndexTheory.SpinCIndex.ProOriginalEvolutionConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
namespace IndexTheory.SpinCIndex.ProOriginalDuhamelConsumer

private theorem exists_backward_forcing_curve
    {κ H₀ G₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup G₀] [NormedSpace ℂ G₀]
    (b : HilbertBasis κ ℂ H₀) (rate : κ → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R₀ : H₀ →L[ℂ] H₀) (hR₀ : ∀ j, R₀ (b j) = (((rate j + 1 : ℝ) : ℂ)⁻¹) • b j)
    (J : G₀ →L[ℂ] H₀) (hJ : Function.Injective J) (Q : H₀ →L[ℂ] G₀)
    (hQ : J.comp Q = R₀ ^ 2)
    (u w : ℝ → H₀) (f : positiveTimeDomain → H₀)
    (hu : ∀ s : positiveTimeDomain, HasDerivAt u (f s - w s) (s : ℝ))
    (hw : ∀ s j, b.repr (w s) j = (rate j : ℂ) * b.repr (u s) j) (T : ℝ) :
    ∃ Φ : ℝ → G₀,
      (∀ a, ∀ ha : a ∈ Ioo 0 T,
        Φ a = resolventHeatLift b rate hrate Q 2 (T-a) (sub_pos.mpr ha.2) (u a)) ∧
      ∀ s, ∀ hs : s ∈ Ioo 0 T, HasDerivAt Φ
        (resolventHeatLift b rate hrate Q 2 (T-s) (sub_pos.mpr hs.2) (f ⟨s, hs.1⟩)) s := by
  let Φ : ℝ → G₀ := fun a => if ha : 0 < T-a then
    resolventHeatLift b rate hrate Q 2 (T-a) ha (u a) else 0
  have hΦ (a : ℝ) (ha : a ∈ Ioo 0 T) :
      Φ a = resolventHeatLift b rate hrate Q 2 (T-a) (sub_pos.mpr ha.2) (u a) :=
    dite_eq_left (sub_pos.mpr ha.2)
  have hinc (a : ℝ) (ha : a ∈ Ioo 0 T) : J (Φ a) =
      b.spectralHeat rate hrate (T-a).toNNReal (u a) := by
    rw [hΦ a ha]
    exact resolventHeatLift_inclusion b rate hrate R₀ hR₀ J Q 2 hQ _ _ _
  refine ⟨Φ, hΦ, ?_⟩
  intro s hs
  have hd := hasDerivAt_liftedHeat_backward_apply b rate hrate R₀ hR₀ J hJ Q 2 hQ
    u (f ⟨s, hs.1⟩ - w s) (w s) Φ hs (hu ⟨s, hs.1⟩) (hw s) hinc
  simpa only [sub_add_cancel] using hd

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

/-- Construct the ACTUAL backwards-heat curve in the SAME faithful regularity
space and prove its derivative is the heat of the independently defined actual
residual. No curve/image equation, derivative or endpoint is assumed. -/
theorem localPositiveParametrix_originalDuhamel_curve [CompactSpace M]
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
    (p : d.centerDomain × positiveSpinors) (T : ℝ) :
    ∃ σ : ℝ → PositiveSmoothL2 C g, ∃ ρ : positiveTimeDomain → PositiveSmoothL2 C g,
      ∃ Φ : ℝ → G,
      (∀ t > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ t) y =
        localPositiveParametrixTime d K N p t y) ∧
      (∀ t y, toSection I (riemannianVolumeMeasure I M g) (ρ t) y =
        localPositiveParametrixResidual d K N (p, t) y) ∧
      (∀ a, ∀ ha : a ∈ Ioo 0 T, Φ a = resolventHeatLift
        (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
        (energyEigenrate_nonneg inc D h hd) Q 2 (T-a) (sub_pos.mpr ha.2)
        (positiveSmoothEmbedding C g (σ a))) ∧
      ∀ s, ∀ hs : s ∈ Ioo 0 T, HasDerivAt Φ
        (resolventHeatLift (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
          (energyEigenrate_nonneg inc D h hd) Q 2 (T-s) (sub_pos.mpr hs.2)
          (positiveSmoothEmbedding C g (ρ ⟨s, hs.1⟩))) s := by
  obtain ⟨σ, ρ, hσ, hρ, hderiv⟩ :=
    localPositiveParametrix_originalDirac_evolution d hcov hK N qGlobal hmatch R hSquare p
  have hR (j : EnergyEigenmode inc D h) :
      energyResolvent inc D h (energyEigenbasis inc D h hc hd j) =
        (((energyEigenrate inc D h j + 1 : ℝ) : ℂ)⁻¹) • energyEigenbasis inc D h hc hd j := by
    exact (energyEigenbasis_apply inc D h hc hd j).trans
      (congrArg (fun a : ℂ => a • energyEigenbasis inc D h hc hd j)
        (energyEigenrate_inv_add_one (𝕜 := ℂ) inc D h j).symm)
  have hw (s : ℝ) := core.smooth_square_repr h hc hd (σ s)
  simp only [hsource] at hw
  obtain ⟨Φ, hΦ, hdΦ⟩ := exists_backward_forcing_curve
    (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
    (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hR J hJ Q hQ
    (fun r => positiveSmoothEmbedding C g (σ r))
    (fun r => positiveSmoothEmbedding C g
      (smoothBundleDiracMinus A g qGlobal hmatch R (smoothBundleDiracPlus A g qGlobal hmatch R (σ r))))
    (fun r => positiveSmoothEmbedding C g (ρ r)) hderiv hw T
  exact ⟨σ, ρ, Φ, hσ, hρ, hΦ, hdΦ⟩

#check @localPositiveParametrix_originalDuhamel_curve
#print axioms localPositiveParametrix_originalDuhamel_curve

/-- Construct the ACTUAL backwards-heat curve in the SAME faithful regularity
space and prove its derivative is the heat of the independently defined actual
residual. No curve/image equation, derivative or endpoint is assumed. -/
theorem localNegativeParametrix_originalDuhamel_curve [CompactSpace M]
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
    (p : d.centerDomain × negativeSpinors) (T : ℝ) :
    ∃ σ : ℝ → NegativeSmoothL2 C g, ∃ ρ : positiveTimeDomain → NegativeSmoothL2 C g,
      ∃ Φ : ℝ → G,
      (∀ t > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ t) y =
        localNegativeParametrixTime d K N p t y) ∧
      (∀ t y, toSection I (riemannianVolumeMeasure I M g) (ρ t) y =
        localNegativeParametrixResidual d K N (p, t) y) ∧
      (∀ a, ∀ ha : a ∈ Ioo 0 T, Φ a = resolventHeatLift
        (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
        (energyEigenrate_nonneg inc D h hd) Q 2 (T-a) (sub_pos.mpr ha.2)
        (negativeSmoothEmbedding C g (σ a))) ∧
      ∀ s, ∀ hs : s ∈ Ioo 0 T, HasDerivAt Φ
        (resolventHeatLift (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
          (energyEigenrate_nonneg inc D h hd) Q 2 (T-s) (sub_pos.mpr hs.2)
          (negativeSmoothEmbedding C g (ρ ⟨s, hs.1⟩))) s := by
  obtain ⟨σ, ρ, hσ, hρ, hderiv⟩ :=
    localNegativeParametrix_originalDirac_evolution d hcov hK N qGlobal hmatch R hSquare p
  have hR (j : EnergyEigenmode inc D h) :
      energyResolvent inc D h (energyEigenbasis inc D h hc hd j) =
        (((energyEigenrate inc D h j + 1 : ℝ) : ℂ)⁻¹) • energyEigenbasis inc D h hc hd j := by
    exact (energyEigenbasis_apply inc D h hc hd j).trans
      (congrArg (fun a : ℂ => a • energyEigenbasis inc D h hc hd j)
        (energyEigenrate_inv_add_one (𝕜 := ℂ) inc D h j).symm)
  have hw (s : ℝ) := core.smooth_square_repr h hc hd (σ s)
  simp only [hsource] at hw
  obtain ⟨Φ, hΦ, hdΦ⟩ := exists_backward_forcing_curve
    (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
    (energyEigenrate_nonneg inc D h hd) (energyResolvent inc D h) hR J hJ Q hQ
    (fun r => negativeSmoothEmbedding C g (σ r))
    (fun r => negativeSmoothEmbedding C g
      (smoothBundleDiracPlus A g qGlobal hmatch R (smoothBundleDiracMinus A g qGlobal hmatch R (σ r))))
    (fun r => negativeSmoothEmbedding C g (ρ r)) hderiv hw T
  exact ⟨σ, ρ, Φ, hσ, hρ, hΦ, hdΦ⟩

#check @localNegativeParametrix_originalDuhamel_curve
#print axioms localNegativeParametrix_originalDuhamel_curve

end IndexTheory.SpinCIndex.ProOriginalDuhamelConsumer
