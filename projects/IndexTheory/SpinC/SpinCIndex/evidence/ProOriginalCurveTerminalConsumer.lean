import SpinCIndex.evidence.ProLocalParametrixTimeConsumer
import SpinCIndex.evidence.ProOriginalTerminalConsumer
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
open IndexTheory.SpinCIndex.ProOriginalTerminalConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
namespace IndexTheory.SpinCIndex.ProOriginalCurveTerminalConsumer

private theorem terminal_positive_paths (T : ℝ) (hT : 0 < T) :
    ∃ θ : ℝ → positiveTimeDomain, ∃ τ : ℝ → ℝ,
      (∀ s, 0 < τ s) ∧ Tendsto θ (𝓝[<] T) (𝓝 ⟨T, hT⟩) ∧
      Tendsto τ (𝓝[<] T) (𝓝 0) ∧
      ∀ s ∈ Ioo 0 T, (θ s : ℝ) = s ∧ τ s = T-s := by
  let θ : ℝ → positiveTimeDomain := fun s => if hs : 0 < s then ⟨s, hs⟩ else ⟨T, hT⟩
  let τ : ℝ → ℝ := fun s => if s < T then T-s else 1
  have hτ (s : ℝ) : 0 < τ s := by
    dsimp only [τ]
    split_ifs with hs
    · exact sub_pos.mpr hs
    · norm_num
  have he (s : ℝ) (hs : s ∈ Ioo 0 T) : (θ s : ℝ) = s ∧ τ s = T-s := by
    constructor
    · simp only [θ, dite_eq_left hs.1]
    · simp only [τ, ite_eq_left hs.2]
  have hid : Tendsto (fun s : ℝ => s) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hθlim : Tendsto θ (𝓝[<] T) (𝓝 ⟨T, hT⟩) := by
    apply tendsto_subtype_rng.mpr
    apply hid.congr'
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact (he s hs).1.symm
  have hτlim : Tendsto τ (𝓝[<] T) (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ => T-s) (𝓝[<] T) (𝓝 0) := by
      have hc : Tendsto (fun _ : ℝ => T) (𝓝[<] T) (𝓝 T) := tendsto_const_nhds
      simpa only [sub_self] using hc.sub hid
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact (he s hs).2.symm
  exact ⟨θ, τ, hτ, hθlim, hτlim, he⟩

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

/-- Specialize the actual original graph/heat limit to s -> T- for the SAME
backwards-heat curve. Its section/image equations come from the actual curve
constructor; bounded evaluation is on the faithful regularity space, not L2. -/
theorem localPositiveParametrix_originalCurve_terminal [CompactSpace M]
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
    (p : d.centerDomain × positiveSpinors) (T : ℝ) (hT : 0 < T)
    (σ : ℝ → PositiveSmoothL2 C g) (Φ : ℝ → G)
    (hσ : ∀ s > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ s) y =
      localPositiveParametrixTime d K N p s y)
    (hΦ : ∀ s, ∀ hs : s ∈ Ioo 0 T, Φ s = resolventHeatLift
      (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
      (energyEigenrate_nonneg inc D h hd) Q 2 (T-s) (sub_pos.mpr hs.2)
      (positiveSmoothEmbedding C g (σ s))) (x : M) :
    Tendsto (fun s => eval x (Φ s)) (𝓝[<] T)
      (𝓝 (localPositiveParametrixTime d K N p T x)) := by
  obtain ⟨θ, τ, hτ, hθlim, hτlim, he⟩ := terminal_positive_paths T hT
  have hz : Tendsto (fun s => (p, θ s)) (𝓝[<] T) (𝓝 (p, (⟨T, hT⟩ : positiveTimeDomain))) :=
    tendsto_const_nhds.prodMk_nhds hθlim
  obtain ⟨u, hu, hlim⟩ := localPositiveParametrix_originalHeat_terminal
    d hcov hK N qGlobal hmatch R hSquare inc D core hsource h hc hd
    J hJ Q hQ lift hlift eval heval (𝓝[<] T)
    (fun s => (p, θ s)) (p, ⟨T, hT⟩) hz τ hτ hτlim
  have hlimit := hlim x
  rw [← localPositiveParametrixTime_eq d K N p ⟨T, hT⟩] at hlimit
  apply hlimit.congr'
  filter_upwards [Ioo_mem_nhdsLT hT] with s hs
  have hθs : θ s = ⟨s, hs.1⟩ := Subtype.ext (he s hs).1
  have hus : u (p, θ s) = σ s := by
    apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g) (u (p, θ s)) y =
      toSection I (riemannianVolumeMeasure I M g) (σ s) y
    rw [hu, hθs, hσ s hs.1, localPositiveParametrixTime_eq d K N p ⟨s, hs.1⟩]
  simp only [(he s hs).2, hus]
  exact (congrArg (eval x) (hΦ s hs)).symm

#check @localPositiveParametrix_originalCurve_terminal
#print axioms localPositiveParametrix_originalCurve_terminal

/-- Specialize the actual original graph/heat limit to s -> T- for the SAME
backwards-heat curve. Its section/image equations come from the actual curve
constructor; bounded evaluation is on the faithful regularity space, not L2. -/
theorem localNegativeParametrix_originalCurve_terminal [CompactSpace M]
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
    (p : d.centerDomain × negativeSpinors) (T : ℝ) (hT : 0 < T)
    (σ : ℝ → NegativeSmoothL2 C g) (Φ : ℝ → G)
    (hσ : ∀ s > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ s) y =
      localNegativeParametrixTime d K N p s y)
    (hΦ : ∀ s, ∀ hs : s ∈ Ioo 0 T, Φ s = resolventHeatLift
      (energyEigenbasis inc D h hc hd) (energyEigenrate inc D h)
      (energyEigenrate_nonneg inc D h hd) Q 2 (T-s) (sub_pos.mpr hs.2)
      (negativeSmoothEmbedding C g (σ s))) (x : M) :
    Tendsto (fun s => eval x (Φ s)) (𝓝[<] T)
      (𝓝 (localNegativeParametrixTime d K N p T x)) := by
  obtain ⟨θ, τ, hτ, hθlim, hτlim, he⟩ := terminal_positive_paths T hT
  have hz : Tendsto (fun s => (p, θ s)) (𝓝[<] T) (𝓝 (p, (⟨T, hT⟩ : positiveTimeDomain))) :=
    tendsto_const_nhds.prodMk_nhds hθlim
  obtain ⟨u, hu, hlim⟩ := localNegativeParametrix_originalHeat_terminal
    d hcov hK N qGlobal hmatch R hSquare inc D core hsource h hc hd
    J hJ Q hQ lift hlift eval heval (𝓝[<] T)
    (fun s => (p, θ s)) (p, ⟨T, hT⟩) hz τ hτ hτlim
  have hlimit := hlim x
  rw [← localNegativeParametrixTime_eq d K N p ⟨T, hT⟩] at hlimit
  apply hlimit.congr'
  filter_upwards [Ioo_mem_nhdsLT hT] with s hs
  have hθs : θ s = ⟨s, hs.1⟩ := Subtype.ext (he s hs).1
  have hus : u (p, θ s) = σ s := by
    apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g) (u (p, θ s)) y =
      toSection I (riemannianVolumeMeasure I M g) (σ s) y
    rw [hu, hθs, hσ s hs.1, localNegativeParametrixTime_eq d K N p ⟨s, hs.1⟩]
  simp only [(he s hs).2, hus]
  exact (congrArg (eval x) (hΦ s hs)).symm

#check @localNegativeParametrix_originalCurve_terminal
#print axioms localNegativeParametrix_originalCurve_terminal

end IndexTheory.SpinCIndex.ProOriginalCurveTerminalConsumer
