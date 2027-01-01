import SpinCIndex.evidence.ProLocalBranchL1Consumer
import IndexTheory.SpinCIndex.KernelRowContinuity
import IndexTheory.SpinCIndex.KernelMovingTime

/-! Static and moving Gaussian endpoints for continuous spectral modes in the
original chiral spinor bundles. Smoothness of the parametrix and its coefficients
is retained; no smooth representative of a spectral mode is assumed. -/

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
namespace IndexTheory.SpinCIndex.ProContinuousBranchKernelConsumer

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
/-- Static initial value of the ACTUAL local parametrix against the original
spectral kernel. Row continuity is proved from continuous original bundle sections and
the explicit spectral bounds; no initial-limit hypothesis is supplied. -/
theorem localPositiveParametrixTime_continuous_static_initial
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain) (ξ : positiveSpinors)
    {κ : Type*} (ψ : κ → ∀ y, C.positiveCore.Fiber y)
    (hcont : ∀ j, Continuous (fun y => TotalSpace.mk' positiveSpinors y (ψ j y)))
    (rate : κ → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (Bψ : ℝ) (hBψ : 0 ≤ Bψ) (m : ℕ)
    (hψ : ∀ j y, ‖ψ j y‖ ≤ Bψ * (rate j + 1)^m)
    {t : ℝ} (ht : 0 < t) (hsum : Summable (fun j => Real.exp (-(t/4)*rate j))) (x : M) :
    Tendsto (fun s => ∫ y, spectralSectionKernel
      ψ rate t x y
      (localPositiveParametrixTime d K N (p, ξ) s y) ∂riemannianVolumeMeasure I M g)
      (𝓝[>] 0) (𝓝 (spectralSectionKernel
        ψ rate t x p
        ((positiveChartCoframe C i p).symm ξ))) := by
  have hsum2 : Summable (fun j => Real.exp (-(t/2)*rate j)) :=
    Real.summable_exp_neg_mul_of_le_time rate hrate (by linarith : t/4 ≤ t/2) hsum
  apply localPositiveParametrixTime_static_initial d hcov hK N p ξ
    (fun y => (spectralSectionKernel
      ψ rate t x y).restrictScalars ℝ)
  intro u
  have hn : Continuous (fun y => ‖toSection I (riemannianVolumeMeasure I M g) u y‖) :=
    IndexTheory.Index.HermitianSectionLocalL2.continuous_norm_section
      (toSection I (riemannianVolumeMeasure I M g) u).contMDiff.continuous
  obtain ⟨Cu, hCu⟩ := isCompact_univ.exists_bound_of_continuousOn hn.continuousOn
  have hu (y : M) : ‖toSection I (riemannianVolumeMeasure I M g) u y‖ ≤ |Cu| :=
    (le_abs_self _).trans ((hCu y (mem_univ y)).trans (le_abs_self _))
  exact continuous_spectralSectionKernel_apply
    ψ rate hrate Bψ hBψ m hψ
    (toSection I (riemannianVolumeMeasure I M g) u) |Cu| (abs_nonneg _) hu
    (fun j => continuous_inner_sections
      (hcont j)
      (toSection I (riemannianVolumeMeasure I M g) u).contMDiff.continuous) ht hsum2 x

#check @localPositiveParametrixTime_continuous_static_initial
#print axioms localPositiveParametrixTime_continuous_static_initial

/-- The initial endpoint with moving time t-s for the SAME actual parametrix
and original spectral kernel. Its static limit, L1 majorant and positive-time
integrability are proved here. The same-kernel identification with the original H4 heat must be supplied
by its separately proved action theorem; it is not an endpoint hypothesis. -/
theorem localPositiveParametrixTime_continuous_moving_initial
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain) (ξ : positiveSpinors)
    {κ : Type*} (ψ : κ → ∀ y, C.positiveCore.Fiber y)
    (hcont : ∀ j, Continuous (fun y => TotalSpace.mk' positiveSpinors y (ψ j y)))
    (rate : κ → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (Bψ : ℝ) (hBψ : 0 ≤ Bψ) (m : ℕ)
    (hψ : ∀ j y, ‖ψ j y‖ ≤ Bψ * (rate j + 1)^m)
    {t : ℝ} (ht : 0 < t) (hsum : Summable (fun j => Real.exp (-(t/4)*rate j))) (x : M) :
    Tendsto (fun s => ∫ y, spectralSectionKernel
      ψ rate (t-s) x y
      (localPositiveParametrixTime d K N (p, ξ) s y) ∂riemannianVolumeMeasure I M g)
      (𝓝[>] 0) (𝓝 (spectralSectionKernel
        ψ rate t x p
        ((positiveChartCoframe C i p).symm ξ))) := by
  apply tendsto_integral_spectralSectionKernel_moving_time
    (riemannianVolumeMeasure I M g)
    ψ rate hrate Bψ hBψ m hψ
    (fun s y => localPositiveParametrixTime d K N (p, ξ) s y) (fun s => t-s) ht hsum x
    (spectralSectionKernel ψ
      rate t x p ((positiveChartCoframe C i p).symm ξ))
  · have hz : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using tendsto_const_nhds.sub hz
  · exact localPositiveParametrixTime_continuous_static_initial d hcov hK N p ξ ψ hcont rate hrate Bψ hBψ m hψ ht hsum x
  · obtain ⟨s, hs, _⟩ := localPositiveParametrix_iterate_smoothL2 d hcov hK N 0
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : 0 < z := hz
    let u := s ((p, ξ), ⟨z, hz0⟩)
    have he (y : M) : toSection I (riemannianVolumeMeasure I M g) u y =
        localPositiveParametrixTime d K N (p, ξ) z y := by
      rw [localPositiveParametrixTime_eq d K N (p, ξ) ⟨z, hz0⟩]
      exact hs ((p, ξ), ⟨z, hz0⟩) y
    constructor
    · have hn := IndexTheory.Index.HermitianSectionLocalL2.continuous_norm_section
        (toSection I (riemannianVolumeMeasure I M g) u).contMDiff.continuous
      simpa only [he] using hn.integrable_of_hasCompactSupport
        (μ := riemannianVolumeMeasure I M g) (HasCompactSupport.of_compactSpace _)
    · intro j
      have hi := continuous_inner_sections
        (hcont j)
        (toSection I (riemannianVolumeMeasure I M g) u).contMDiff.continuous
      simpa only [he] using hi.integrable_of_hasCompactSupport
        (μ := riemannianVolumeMeasure I M g) (HasCompactSupport.of_compactSpace _)
  · exact localPositiveParametrixTime_L1_bound d hcov hK N p ξ

#check @localPositiveParametrixTime_continuous_moving_initial
#print axioms localPositiveParametrixTime_continuous_moving_initial

/-- Static initial value of the ACTUAL local parametrix against the original
spectral kernel. Row continuity is proved from continuous original bundle sections and
the explicit spectral bounds; no initial-limit hypothesis is supplied. -/
theorem localNegativeParametrixTime_continuous_static_initial
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain) (ξ : negativeSpinors)
    {κ : Type*} (ψ : κ → ∀ y, C.negativeCore.Fiber y)
    (hcont : ∀ j, Continuous (fun y => TotalSpace.mk' negativeSpinors y (ψ j y)))
    (rate : κ → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (Bψ : ℝ) (hBψ : 0 ≤ Bψ) (m : ℕ)
    (hψ : ∀ j y, ‖ψ j y‖ ≤ Bψ * (rate j + 1)^m)
    {t : ℝ} (ht : 0 < t) (hsum : Summable (fun j => Real.exp (-(t/4)*rate j))) (x : M) :
    Tendsto (fun s => ∫ y, spectralSectionKernel
      ψ rate t x y
      (localNegativeParametrixTime d K N (p, ξ) s y) ∂riemannianVolumeMeasure I M g)
      (𝓝[>] 0) (𝓝 (spectralSectionKernel
        ψ rate t x p
        ((negativeChartCoframe C i p).symm ξ))) := by
  have hsum2 : Summable (fun j => Real.exp (-(t/2)*rate j)) :=
    Real.summable_exp_neg_mul_of_le_time rate hrate (by linarith : t/4 ≤ t/2) hsum
  apply localNegativeParametrixTime_static_initial d hcov hK N p ξ
    (fun y => (spectralSectionKernel
      ψ rate t x y).restrictScalars ℝ)
  intro u
  have hn : Continuous (fun y => ‖toSection I (riemannianVolumeMeasure I M g) u y‖) :=
    IndexTheory.Index.HermitianSectionLocalL2.continuous_norm_section
      (toSection I (riemannianVolumeMeasure I M g) u).contMDiff.continuous
  obtain ⟨Cu, hCu⟩ := isCompact_univ.exists_bound_of_continuousOn hn.continuousOn
  have hu (y : M) : ‖toSection I (riemannianVolumeMeasure I M g) u y‖ ≤ |Cu| :=
    (le_abs_self _).trans ((hCu y (mem_univ y)).trans (le_abs_self _))
  exact continuous_spectralSectionKernel_apply
    ψ rate hrate Bψ hBψ m hψ
    (toSection I (riemannianVolumeMeasure I M g) u) |Cu| (abs_nonneg _) hu
    (fun j => continuous_inner_sections
      (hcont j)
      (toSection I (riemannianVolumeMeasure I M g) u).contMDiff.continuous) ht hsum2 x

#check @localNegativeParametrixTime_continuous_static_initial
#print axioms localNegativeParametrixTime_continuous_static_initial

/-- The initial endpoint with moving time t-s for the SAME actual parametrix
and original spectral kernel. Its static limit, L1 majorant and positive-time
integrability are proved here. The same-kernel identification with the original H4 heat must be supplied
by its separately proved action theorem; it is not an endpoint hypothesis. -/
theorem localNegativeParametrixTime_continuous_moving_initial
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain) (ξ : negativeSpinors)
    {κ : Type*} (ψ : κ → ∀ y, C.negativeCore.Fiber y)
    (hcont : ∀ j, Continuous (fun y => TotalSpace.mk' negativeSpinors y (ψ j y)))
    (rate : κ → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (Bψ : ℝ) (hBψ : 0 ≤ Bψ) (m : ℕ)
    (hψ : ∀ j y, ‖ψ j y‖ ≤ Bψ * (rate j + 1)^m)
    {t : ℝ} (ht : 0 < t) (hsum : Summable (fun j => Real.exp (-(t/4)*rate j))) (x : M) :
    Tendsto (fun s => ∫ y, spectralSectionKernel
      ψ rate (t-s) x y
      (localNegativeParametrixTime d K N (p, ξ) s y) ∂riemannianVolumeMeasure I M g)
      (𝓝[>] 0) (𝓝 (spectralSectionKernel
        ψ rate t x p
        ((negativeChartCoframe C i p).symm ξ))) := by
  apply tendsto_integral_spectralSectionKernel_moving_time
    (riemannianVolumeMeasure I M g)
    ψ rate hrate Bψ hBψ m hψ
    (fun s y => localNegativeParametrixTime d K N (p, ξ) s y) (fun s => t-s) ht hsum x
    (spectralSectionKernel ψ
      rate t x p ((negativeChartCoframe C i p).symm ξ))
  · have hz : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using tendsto_const_nhds.sub hz
  · exact localNegativeParametrixTime_continuous_static_initial d hcov hK N p ξ ψ hcont rate hrate Bψ hBψ m hψ ht hsum x
  · obtain ⟨s, hs, _⟩ := localNegativeParametrix_iterate_smoothL2 d hcov hK N 0
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : 0 < z := hz
    let u := s ((p, ξ), ⟨z, hz0⟩)
    have he (y : M) : toSection I (riemannianVolumeMeasure I M g) u y =
        localNegativeParametrixTime d K N (p, ξ) z y := by
      rw [localNegativeParametrixTime_eq d K N (p, ξ) ⟨z, hz0⟩]
      exact hs ((p, ξ), ⟨z, hz0⟩) y
    constructor
    · have hn := IndexTheory.Index.HermitianSectionLocalL2.continuous_norm_section
        (toSection I (riemannianVolumeMeasure I M g) u).contMDiff.continuous
      simpa only [he] using hn.integrable_of_hasCompactSupport
        (μ := riemannianVolumeMeasure I M g) (HasCompactSupport.of_compactSpace _)
    · intro j
      have hi := continuous_inner_sections
        (hcont j)
        (toSection I (riemannianVolumeMeasure I M g) u).contMDiff.continuous
      simpa only [he] using hi.integrable_of_hasCompactSupport
        (μ := riemannianVolumeMeasure I M g) (HasCompactSupport.of_compactSpace _)
  · exact localNegativeParametrixTime_L1_bound d hcov hK N p ξ

#check @localNegativeParametrixTime_continuous_moving_initial
#print axioms localNegativeParametrixTime_continuous_moving_initial

end IndexTheory.SpinCIndex.ProContinuousBranchKernelConsumer
