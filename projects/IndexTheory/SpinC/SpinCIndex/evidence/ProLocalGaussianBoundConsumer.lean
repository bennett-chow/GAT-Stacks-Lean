import SpinCIndex.evidence.ProLocalSourceParameterConsumer
import SpinCIndex.evidence.ProLocalCompactGeometryConsumer
import SpinCIndex.evidence.ProGaussianBoundsConsumer
import SpinCIndex.evidence.ProBundleSupportConsumer
import SpinCIndex.evidence.ProCompactSourceTimeConsumer

/-! Compact uniform Gaussian bounds for the actual retained local coefficients. -/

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
open IndexTheory.SpinCIndex.ProGaussianBoundsConsumer
open IndexTheory.SpinCIndex.ProBundleSupportConsumer
open IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer
open IndexTheory.SpinCIndex.ProCompactSourceTimeConsumer
namespace IndexTheory.SpinCIndex.ProLocalGaussianBoundConsumer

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

local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors

/-- Uniform original-fiber Gaussian estimates on compact center sets, the
original source unit ball, all outputs and positive times down to zero.
The coefficient, phase, cutoff, connection and potential are unchanged. -/
theorem localPositiveCutoffGaussian_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k r : ℕ) :
    let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ r,
      ‖t ^ (2 * j) • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localPositiveCutoffCoefficient d K (fun _ => ξ) k p x)) y‖ ≤
        Cb * Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) := by
  let _ := hcov
  let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
  let T := (fun z : d.centerDomain × Model4 => (z.1, framedSlice g hEnorm q B z.1 z.2)) ''
    (Kc ×ˢ Metric.closedBall (0 : Model4) (2 * d.radius))
  obtain ⟨hT, hTD, hsupport⟩ := localFamily_compact_cutoff_range d hKc
  let U : Set ((((d.centerDomain × positiveSpinors) × ℝ)) × M) :=
    {z | ((z.1.1.1 : M), z.2) ∈ d.outputDomain}
  have hπ : ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod I) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × ℝ)) × M => ((z.1.1.1 : M), z.2)) :=
    (contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_fst)).prodMap contMDiff_id
  have hU : IsOpen U := d.outputDomain.isOpen.preimage hπ.continuous
  have he : ContMDiffOn (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × ℝ)) × M =>
        jointBranchPhase g hEnorm B ((z.1.1.1 : M), z.2)) U :=
    (localFamily_phase_smooth d).comp hπ.contMDiffOn (fun _ hz => hz)
  have hσ : ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I)
      (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × ℝ)) × M =>
        (⟨z.2, localPositiveCutoffCoefficient d K (fun _ => z.1.1.2) k z.1.1.1 z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) :=
    (localPositiveCutoffCoefficient_source_smooth d hcov hK k).comp
      (contMDiff_fst.prodMap contMDiff_id)
  have hCU : sourceTimeSet (F := positiveSpinors) T ⊆ U := by
    intro z hz
    exact hTD ((mem_sourceTimeSet z).mp hz).1
  obtain ⟨Cb, hCb, hb⟩ := originalPositiveGaussianBound
    (IP := (I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)) A g K hK hU
    (e := fun p y => jointBranchPhase g hEnorm B ((p.1.1 : M), y))
    (τ := fun p => p.2)
    (σ := fun p y => localPositiveCutoffCoefficient d K (fun _ => p.1.2) k p.1.1 y) he contMDiff_snd hσ.contMDiffOn
    (sourceTimeSet_isCompact hT) hCU r
  refine ⟨Cb, hCb, ?_⟩
  intro p hp ξ hξ t ht ht1 y j hj
  by_cases hy : (p, y) ∈ tsupport d.cutoff
  · exact hb (((p, ξ), t), y)
      ((mem_sourceTimeSet _).mpr ⟨hsupport (p, y) hp hy, hξ, ht.le, ht1⟩) ht.ne' j hj
  · have hs : ∀ᶠ x in 𝓝 y,
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localPositiveCutoffCoefficient d K (fun _ => ξ) k p x = 0 := by
      filter_upwards [family_cutoff_slice_eventually_zero d.cutoff hy] with x hx
      simp only [localPositiveCutoffCoefficient, hx, zero_smul, smul_zero]
    have hz := (iterate_bundleOperator_eventually_zero g A.positiveCovariantDerivative K hs j).self_of_nhds
    change ((L^[j]) _) y = 0 at hz
    change ‖t ^ (2 * j) • ((L^[j]) _) y‖ ≤ _
    rw [hz, smul_zero, norm_zero]
    exact mul_nonneg hCb (Real.exp_pos _).le

#check @localPositiveCutoffGaussian_bound
#print axioms localPositiveCutoffGaussian_bound

/-- Uniform original-fiber Gaussian estimates on compact center sets, the
original source unit ball, all outputs and positive times down to zero.
The coefficient, phase, cutoff, connection and potential are unchanged. -/
theorem localNegativeCutoffGaussian_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k r : ℕ) :
    let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ r,
      ‖t ^ (2 * j) • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localNegativeCutoffCoefficient d K (fun _ => ξ) k p x)) y‖ ≤
        Cb * Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) := by
  let _ := hcov
  let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
  let T := (fun z : d.centerDomain × Model4 => (z.1, framedSlice g hEnorm q B z.1 z.2)) ''
    (Kc ×ˢ Metric.closedBall (0 : Model4) (2 * d.radius))
  obtain ⟨hT, hTD, hsupport⟩ := localFamily_compact_cutoff_range d hKc
  let U : Set ((((d.centerDomain × negativeSpinors) × ℝ)) × M) :=
    {z | ((z.1.1.1 : M), z.2) ∈ d.outputDomain}
  have hπ : ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod I) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × ℝ)) × M => ((z.1.1.1 : M), z.2)) :=
    (contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_fst)).prodMap contMDiff_id
  have hU : IsOpen U := d.outputDomain.isOpen.preimage hπ.continuous
  have he : ContMDiffOn (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × ℝ)) × M =>
        jointBranchPhase g hEnorm B ((z.1.1.1 : M), z.2)) U :=
    (localFamily_phase_smooth d).comp hπ.contMDiffOn (fun _ hz => hz)
  have hσ : ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I)
      (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × ℝ)) × M =>
        (⟨z.2, localNegativeCutoffCoefficient d K (fun _ => z.1.1.2) k z.1.1.1 z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) :=
    (localNegativeCutoffCoefficient_source_smooth d hcov hK k).comp
      (contMDiff_fst.prodMap contMDiff_id)
  have hCU : sourceTimeSet (F := negativeSpinors) T ⊆ U := by
    intro z hz
    exact hTD ((mem_sourceTimeSet z).mp hz).1
  obtain ⟨Cb, hCb, hb⟩ := originalNegativeGaussianBound
    (IP := (I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)) A g K hK hU
    (e := fun p y => jointBranchPhase g hEnorm B ((p.1.1 : M), y))
    (τ := fun p => p.2)
    (σ := fun p y => localNegativeCutoffCoefficient d K (fun _ => p.1.2) k p.1.1 y) he contMDiff_snd hσ.contMDiffOn
    (sourceTimeSet_isCompact hT) hCU r
  refine ⟨Cb, hCb, ?_⟩
  intro p hp ξ hξ t ht ht1 y j hj
  by_cases hy : (p, y) ∈ tsupport d.cutoff
  · exact hb (((p, ξ), t), y)
      ((mem_sourceTimeSet _).mpr ⟨hsupport (p, y) hp hy, hξ, ht.le, ht1⟩) ht.ne' j hj
  · have hs : ∀ᶠ x in 𝓝 y,
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localNegativeCutoffCoefficient d K (fun _ => ξ) k p x = 0 := by
      filter_upwards [family_cutoff_slice_eventually_zero d.cutoff hy] with x hx
      simp only [localNegativeCutoffCoefficient, hx, zero_smul, smul_zero]
    have hz := (iterate_bundleOperator_eventually_zero g A.negativeCovariantDerivative K hs j).self_of_nhds
    change ((L^[j]) _) y = 0 at hz
    change ‖t ^ (2 * j) • ((L^[j]) _) y‖ ≤ _
    rw [hz, smul_zero, norm_zero]
    exact mul_nonneg hCb (Real.exp_pos _).le

#check @localNegativeCutoffGaussian_bound
#print axioms localNegativeCutoffGaussian_bound

end IndexTheory.SpinCIndex.ProLocalGaussianBoundConsumer
