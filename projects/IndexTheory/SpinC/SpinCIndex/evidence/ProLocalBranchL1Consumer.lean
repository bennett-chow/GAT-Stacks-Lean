import SpinCIndex.evidence.ProLocalBranchInitialConsumer
import IndexTheory.Index.HermitianSectionLocalL2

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
namespace IndexTheory.SpinCIndex.ProLocalBranchL1Consumer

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

/-- The actual finite parametrix has uniformly bounded original L1 mass as
positive time tends to zero. The proof uses the actual supported coefficients
and their norm-valued branch Gaussian limit, not a desired kernel endpoint. -/
theorem localPositiveParametrixTime_L1_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain) (ξ : positiveSpinors) :
    ∃ Cb : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∫ y, ‖localPositiveParametrixTime d K N (p, ξ) t y‖
        ∂riemannianVolumeMeasure I M g ≤ Cb := by
  classical
  let β (k : ℕ) : PositiveSmoothL2 C g :=
    ⟨localPositiveCutoffCoefficient d K (fun _ => ξ) k p,
      (localPositiveCutoffCoefficient_source_smooth d hcov hK k).comp
        ((contMDiff_const (c := (p, ξ))).prodMk contMDiff_id)⟩
  have hnorm (s : PositiveSmoothL2 C g) :
      Continuous (fun y => ‖toSection I (riemannianVolumeMeasure I M g) s y‖) :=
    IndexTheory.Index.HermitianSectionLocalL2.continuous_norm_section
      (toSection I (riemannianVolumeMeasure I M g) s).contMDiff.continuous
  let a (k : ℕ) (y : M) : ℝ := ‖localPositiveCutoffCoefficient d K (fun _ => ξ) k p y‖
  let pref (t : ℝ) := (4 * Real.pi * t) ^ (-(4 : ℝ) / 2)
  let G (t : ℝ) (y : M) := pref t * Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2*t))
  let majorant (t : ℝ) (y : M) := G t y * ∑ k ∈ Finset.range (N+1), t^k * a k y
  have hlim : Tendsto (fun t => ∫ y, majorant t y ∂riemannianVolumeMeasure I M g)
      (𝓝[>] 0) (𝓝 (a 0 p)) := by
    simpa only [majorant, G, pref, jointBranchPhase, Model4, finrank_euclideanSpace_fin,
      Nat.cast_ofNat, smul_eq_mul] using tendsto_integral_supported_branch_gaussian_polynomial
        (B.fixed p) (localBranch_zero_mem d p) N (fun y => d.cutoff (p, y))
        (HasCompactSupport.of_compactSpace _) (by rw [localCutoff_center d p]; exact one_ne_zero)
        (localCutoff_branch_support d p) a (fun k _ => hnorm (β k))
        (fun k _ y hy => by simp only [a, localPositiveCutoffCoefficient, hy, zero_smul, norm_zero])
  refine ⟨a 0 p + 1, ?_⟩
  filter_upwards [hlim.eventually (ge_mem_nhds (show a 0 p < a 0 p + 1 by linarith)),
    self_mem_nhdsWithin] with t hbound ht
  have ht0 : 0 < t := ht
  have hpre : 0 ≤ pref t := Real.rpow_nonneg (by positivity) _
  have hG : ∀ y, 0 ≤ G t y := fun y => mul_nonneg hpre (Real.exp_pos _).le
  have hi (k : ℕ) : Integrable
      (fun y => Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2*t)) * a k y)
      (riemannianVolumeMeasure I M g) := by
    obtain ⟨s, hs, _⟩ := localPositiveCutoffGaussian_smoothL2 d hcov hK k
    have hh := (hnorm (s ((p, ξ), ⟨t, ht0⟩))).integrable_of_hasCompactSupport
      (μ := riemannianVolumeMeasure I M g) (HasCompactSupport.of_compactSpace _)
    simpa only [hs, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, a] using hh
  have himaj : Integrable (majorant t) (riemannianVolumeMeasure I M g) := by
    have hh := integrable_finsetSum (Finset.range (N+1))
      (fun k _ => (hi k).const_mul (pref t * t^k))
    convert hh using 1
    funext y
    simp only [majorant, G, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hpt (y : M) : ‖localPositiveParametrixTime d K N (p, ξ) t y‖ ≤ majorant t y := by
    simp only [localPositiveParametrixTime, bundleGaussianPolynomial]
    rw [norm_smul, Real.norm_of_nonneg (hG y)]
    apply mul_le_mul_of_nonneg_left _ (hG y)
    calc
      _ ≤ ∑ k ∈ Finset.range (N+1), ‖t^k • localPositiveCutoffCoefficient d K (fun _ => ξ) k p y‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg ht0.le _), a]
  exact (integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
    himaj (Eventually.of_forall hpt)).trans hbound

#check @localPositiveParametrixTime_L1_bound
#print axioms localPositiveParametrixTime_L1_bound

/-- The actual finite parametrix has uniformly bounded original L1 mass as
positive time tends to zero. The proof uses the actual supported coefficients
and their norm-valued branch Gaussian limit, not a desired kernel endpoint. -/
theorem localNegativeParametrixTime_L1_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain) (ξ : negativeSpinors) :
    ∃ Cb : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∫ y, ‖localNegativeParametrixTime d K N (p, ξ) t y‖
        ∂riemannianVolumeMeasure I M g ≤ Cb := by
  classical
  let β (k : ℕ) : NegativeSmoothL2 C g :=
    ⟨localNegativeCutoffCoefficient d K (fun _ => ξ) k p,
      (localNegativeCutoffCoefficient_source_smooth d hcov hK k).comp
        ((contMDiff_const (c := (p, ξ))).prodMk contMDiff_id)⟩
  have hnorm (s : NegativeSmoothL2 C g) :
      Continuous (fun y => ‖toSection I (riemannianVolumeMeasure I M g) s y‖) :=
    IndexTheory.Index.HermitianSectionLocalL2.continuous_norm_section
      (toSection I (riemannianVolumeMeasure I M g) s).contMDiff.continuous
  let a (k : ℕ) (y : M) : ℝ := ‖localNegativeCutoffCoefficient d K (fun _ => ξ) k p y‖
  let pref (t : ℝ) := (4 * Real.pi * t) ^ (-(4 : ℝ) / 2)
  let G (t : ℝ) (y : M) := pref t * Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2*t))
  let majorant (t : ℝ) (y : M) := G t y * ∑ k ∈ Finset.range (N+1), t^k * a k y
  have hlim : Tendsto (fun t => ∫ y, majorant t y ∂riemannianVolumeMeasure I M g)
      (𝓝[>] 0) (𝓝 (a 0 p)) := by
    simpa only [majorant, G, pref, jointBranchPhase, Model4, finrank_euclideanSpace_fin,
      Nat.cast_ofNat, smul_eq_mul] using tendsto_integral_supported_branch_gaussian_polynomial
        (B.fixed p) (localBranch_zero_mem d p) N (fun y => d.cutoff (p, y))
        (HasCompactSupport.of_compactSpace _) (by rw [localCutoff_center d p]; exact one_ne_zero)
        (localCutoff_branch_support d p) a (fun k _ => hnorm (β k))
        (fun k _ y hy => by simp only [a, localNegativeCutoffCoefficient, hy, zero_smul, norm_zero])
  refine ⟨a 0 p + 1, ?_⟩
  filter_upwards [hlim.eventually (ge_mem_nhds (show a 0 p < a 0 p + 1 by linarith)),
    self_mem_nhdsWithin] with t hbound ht
  have ht0 : 0 < t := ht
  have hpre : 0 ≤ pref t := Real.rpow_nonneg (by positivity) _
  have hG : ∀ y, 0 ≤ G t y := fun y => mul_nonneg hpre (Real.exp_pos _).le
  have hi (k : ℕ) : Integrable
      (fun y => Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2*t)) * a k y)
      (riemannianVolumeMeasure I M g) := by
    obtain ⟨s, hs, _⟩ := localNegativeCutoffGaussian_smoothL2 d hcov hK k
    have hh := (hnorm (s ((p, ξ), ⟨t, ht0⟩))).integrable_of_hasCompactSupport
      (μ := riemannianVolumeMeasure I M g) (HasCompactSupport.of_compactSpace _)
    simpa only [hs, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, a] using hh
  have himaj : Integrable (majorant t) (riemannianVolumeMeasure I M g) := by
    have hh := integrable_finsetSum (Finset.range (N+1))
      (fun k _ => (hi k).const_mul (pref t * t^k))
    convert hh using 1
    funext y
    simp only [majorant, G, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hpt (y : M) : ‖localNegativeParametrixTime d K N (p, ξ) t y‖ ≤ majorant t y := by
    simp only [localNegativeParametrixTime, bundleGaussianPolynomial]
    rw [norm_smul, Real.norm_of_nonneg (hG y)]
    apply mul_le_mul_of_nonneg_left _ (hG y)
    calc
      _ ≤ ∑ k ∈ Finset.range (N+1), ‖t^k • localNegativeCutoffCoefficient d K (fun _ => ξ) k p y‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg ht0.le _), a]
  exact (integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
    himaj (Eventually.of_forall hpt)).trans hbound

#check @localNegativeParametrixTime_L1_bound
#print axioms localNegativeParametrixTime_L1_bound

end IndexTheory.SpinCIndex.ProLocalBranchL1Consumer
