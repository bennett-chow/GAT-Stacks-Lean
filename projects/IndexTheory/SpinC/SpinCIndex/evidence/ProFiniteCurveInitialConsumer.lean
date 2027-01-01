import SpinCIndex.evidence.ProLocalBranchL1Consumer
import IndexTheory.SpinCIndex.KernelRowContinuity
import IndexTheory.SpinCIndex.KernelMovingTime
import SpinCIndex.evidence.ProCompletedKernelActionConsumer
import SpinCIndex.evidence.ProContinuousBranchKernelConsumer

/-! The original backwards-heat curve has the completed finite-kernel initial
value. The Gaussian endpoint and heat action are derived from the same
completed evaluation data, without smooth spectral representatives. -/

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
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalLeadingCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalBranchGeometryConsumer
open IndexTheory.SpinCIndex.ProSupportedBranchGaussianConsumer
open IndexTheory.SpinCIndex.ProLocalBranchInitialConsumer
open IndexTheory.SpinCIndex.ProLocalBranchL1Consumer
namespace IndexTheory.SpinCIndex.ProFiniteCurveInitialConsumer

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

open ProContinuousBranchKernelConsumer ProCompletedSpectralModesConsumer
open ProCompletedKernelConsumer ProCompletedKernelActionConsumer

private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The original backwards-heat curve tends to the same completed kernel column.
The initial limit, polynomial mode bound and kernel-action match are derived;
the displayed smooth-section and curve equations are their original constructors'
outputs. No smooth eigenvector, index or characteristic-number input is used. -/
theorem localPositiveParametrix_finiteCurve_initial
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N : ℕ) {κ : Type*}
    (basis : HilbertBasis κ ℂ (PositiveL2Space C g))
    (rate : κ → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : PositiveL2Space C g →L[ℂ] PositiveL2Space C g)
    (hR : ∀ j, R (basis j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • basis j)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (J : G →L[ℂ] PositiveL2Space C g) (hJ : Function.Injective J)
    (Q : PositiveL2Space C g →L[ℂ] G) (hQ : J.comp Q = R ^ 2)
    (lift : PositiveSmoothL2 C g →ₗ[ℂ] G)
    (hlift : ∀ s, J (lift s) = positiveSmoothEmbedding C g s)
    (ev : ∀ x, G →L[ℂ] C.positiveCore.Fiber x)
    (heval : ∀ s x, ev x (lift s) = toSection I (riemannianVolumeMeasure I M g) s x)
    (hi : ∀ w, Integrable (fun x => ‖ev x w‖ ^ 2) (riemannianVolumeMeasure I M g))
    (hn : ∀ w, (∫ x, ‖ev x w‖ ^ 2 ∂riemannianVolumeMeasure I M g) = ‖J w‖ ^ 2)
    (hcont : ∀ w, Continuous (fun x => TotalSpace.mk' positiveSpinors x (ev x w)))
    (Be : ℝ) (hBe : 0 ≤ Be) (hEval : ∀ x, ‖ev x‖ ≤ Be)
    (p : d.centerDomain) (ξ : positiveSpinors) {t : ℝ} (ht : 0 < t)
    (hsum : Summable (fun j => Real.exp (-(t / 4) * rate j))) (x : M)
    (σ : ℝ → PositiveSmoothL2 C g) (Φ : ℝ → G)
    (hσ : ∀ s > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ s) y =
      localPositiveParametrixTime d K N (p, ξ) s y)
    (hΦ : ∀ s, ∀ hs : s ∈ Ioo 0 t, Φ s =
      resolventHeatLift basis rate hrate Q 2 (t-s) (sub_pos.mpr hs.2)
        (positiveSmoothEmbedding C g (σ s))) :
    Tendsto (fun s => ev x (Φ s)) (𝓝[>] 0)
      (𝓝 (completedSpectralKernel basis rate Q 2 ev t x p
        ((positiveChartCoframe C i p).symm ξ))) := by
  have hb := completedSpectralMode_evaluation_bound basis rate hrate Q 2 ev Be hEval
  have hlim := localPositiveParametrixTime_continuous_moving_initial d hcov hK N p ξ
    (fun j y => ev y (completedSpectralMode basis rate Q 2 j))
    (fun j => hcont (completedSpectralMode basis rate Q 2 j)) rate hrate
    (Be * ‖Q‖) (mul_nonneg hBe (norm_nonneg _)) 2 hb ht hsum x
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT (show 0 < t / 2 by positivity)] with s hs
  have hst : s ∈ Ioo 0 t := ⟨hs.1, lt_trans hs.2 (by linarith)⟩
  have he := (completedSpectralKernel_integral_action (riemannianVolumeMeasure I M g)
    basis rate hrate R hR J hJ Q 2 hQ ev hi hn Be hBe hEval
    (sub_pos.mpr hst.2)
    (Real.summable_exp_neg_mul_of_le_time rate hrate
      (by linarith [hs.2] : t / 4 ≤ (t-s) / 2) hsum) (lift (σ s)) x).2
  rw [hlift] at he
  rw [hΦ s hst, he]
  apply integral_congr_ae
  filter_upwards with y
  rw [heval, hσ s hs.1]
  rfl

#check @localPositiveParametrix_finiteCurve_initial
#print axioms localPositiveParametrix_finiteCurve_initial

/-- The original backwards-heat curve tends to the same completed kernel column.
The initial limit, polynomial mode bound and kernel-action match are derived;
the displayed smooth-section and curve equations are their original constructors'
outputs. No smooth eigenvector, index or characteristic-number input is used. -/
theorem localNegativeParametrix_finiteCurve_initial
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N : ℕ) {κ : Type*}
    (basis : HilbertBasis κ ℂ (NegativeL2Space C g))
    (rate : κ → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : NegativeL2Space C g →L[ℂ] NegativeL2Space C g)
    (hR : ∀ j, R (basis j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • basis j)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (J : G →L[ℂ] NegativeL2Space C g) (hJ : Function.Injective J)
    (Q : NegativeL2Space C g →L[ℂ] G) (hQ : J.comp Q = R ^ 2)
    (lift : NegativeSmoothL2 C g →ₗ[ℂ] G)
    (hlift : ∀ s, J (lift s) = negativeSmoothEmbedding C g s)
    (ev : ∀ x, G →L[ℂ] C.negativeCore.Fiber x)
    (heval : ∀ s x, ev x (lift s) = toSection I (riemannianVolumeMeasure I M g) s x)
    (hi : ∀ w, Integrable (fun x => ‖ev x w‖ ^ 2) (riemannianVolumeMeasure I M g))
    (hn : ∀ w, (∫ x, ‖ev x w‖ ^ 2 ∂riemannianVolumeMeasure I M g) = ‖J w‖ ^ 2)
    (hcont : ∀ w, Continuous (fun x => TotalSpace.mk' negativeSpinors x (ev x w)))
    (Be : ℝ) (hBe : 0 ≤ Be) (hEval : ∀ x, ‖ev x‖ ≤ Be)
    (p : d.centerDomain) (ξ : negativeSpinors) {t : ℝ} (ht : 0 < t)
    (hsum : Summable (fun j => Real.exp (-(t / 4) * rate j))) (x : M)
    (σ : ℝ → NegativeSmoothL2 C g) (Φ : ℝ → G)
    (hσ : ∀ s > 0, ∀ y, toSection I (riemannianVolumeMeasure I M g) (σ s) y =
      localNegativeParametrixTime d K N (p, ξ) s y)
    (hΦ : ∀ s, ∀ hs : s ∈ Ioo 0 t, Φ s =
      resolventHeatLift basis rate hrate Q 2 (t-s) (sub_pos.mpr hs.2)
        (negativeSmoothEmbedding C g (σ s))) :
    Tendsto (fun s => ev x (Φ s)) (𝓝[>] 0)
      (𝓝 (completedSpectralKernel basis rate Q 2 ev t x p
        ((negativeChartCoframe C i p).symm ξ))) := by
  have hb := completedSpectralMode_evaluation_bound basis rate hrate Q 2 ev Be hEval
  have hlim := localNegativeParametrixTime_continuous_moving_initial d hcov hK N p ξ
    (fun j y => ev y (completedSpectralMode basis rate Q 2 j))
    (fun j => hcont (completedSpectralMode basis rate Q 2 j)) rate hrate
    (Be * ‖Q‖) (mul_nonneg hBe (norm_nonneg _)) 2 hb ht hsum x
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT (show 0 < t / 2 by positivity)] with s hs
  have hst : s ∈ Ioo 0 t := ⟨hs.1, lt_trans hs.2 (by linarith)⟩
  have he := (completedSpectralKernel_integral_action (riemannianVolumeMeasure I M g)
    basis rate hrate R hR J hJ Q 2 hQ ev hi hn Be hBe hEval
    (sub_pos.mpr hst.2)
    (Real.summable_exp_neg_mul_of_le_time rate hrate
      (by linarith [hs.2] : t / 4 ≤ (t-s) / 2) hsum) (lift (σ s)) x).2
  rw [hlift] at he
  rw [hΦ s hst, he]
  apply integral_congr_ae
  filter_upwards with y
  rw [heval, hσ s hs.1]
  rfl

#check @localNegativeParametrix_finiteCurve_initial
#print axioms localNegativeParametrix_finiteCurve_initial

end IndexTheory.SpinCIndex.ProFiniteCurveInitialConsumer
