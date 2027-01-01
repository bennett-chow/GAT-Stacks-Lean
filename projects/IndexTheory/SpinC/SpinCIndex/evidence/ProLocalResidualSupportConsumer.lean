import SpinCIndex.evidence.ProLocalParametrixResidualConsumer
import SpinCIndex.evidence.ProBundleSupportConsumer
import SpinCIndex.evidence.ProLocalGaussianSmoothConsumer
import SpinCIndex.evidence.ProLocalParametrixConsumer
import SpinCIndex.evidence.ProLocalParametrixTimeConsumer
import SpinCIndex.evidence.ProLocalParametrixDerivativeConsumer

/-! Closed support and exterior vanishing of the ACTUAL residual iterates.

Use zero spatial germs, not pointwise cutoff vanishing, to control the
connection Laplacian. Every finite raw iterate stays in the SAME support. -/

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
open IndexTheory.SpinCIndex.ProJointL2ContinuityConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixDerivativeConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer
open IndexTheory.SpinCIndex.ProBundleSupportConsumer
namespace IndexTheory.SpinCIndex.ProLocalResidualSupportConsumer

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

/-- The actual residual and all its raw L-iterates retain the SAME joint
closed cutoff support. No pointwise-vanishing inference about derivatives is used. -/
theorem localPositiveParametrixResidual_iterate_tsupport_subset
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (N j : ℕ) :
    tsupport (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
      ‖((fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x))^[j])
        (localPositiveParametrixResidual d K N z.1) z.2‖) ⊆
      {z | (z.1.1.1, z.2) ∈ tsupport d.cutoff} := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  apply (iterate_bundleOperator_norm_tsupport_subset g A.positiveCovariantDerivative K
    (localPositiveParametrixResidual d K N) j).trans
  apply closure_minimal ?_
    ((isClosed_tsupport d.cutoff).preimage
      (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk continuous_snd))
  intro z hz
  by_contra hout
  have hχ : ∀ᶠ x in 𝓝 z.2, d.cutoff (z.1.1.1, x) = 0 :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hout)
  have hP : ∀ᶠ x in 𝓝 z.2, localPositiveParametrix d K N z.1 x = 0 := by
    filter_upwards [hχ] with x hx
    simp [localPositiveParametrix, localPositiveCutoffCoefficient, hx]
  have hΔ := rawBundleConnLap_eq_zero_of_eventuallyEq_zero g A.positiveCovariantDerivative hP
  have hD : localPositiveParametrixTimeDerivative d K N z.1.1 z.1.2 z.2 = 0 := by
    simp [localPositiveParametrixTimeDerivative, localPositiveCutoffCoefficient, hχ.self_of_nhds]
  have hF : localPositiveParametrixResidual d K N z.1 z.2 = 0 := by
    simp only [localPositiveParametrixResidual, hD, hΔ, hP.self_of_nhds, map_zero, sub_self]
  exact hz (norm_eq_zero.mpr hF)

/-- Outside the retained chart, every finite residual iterate is exactly
zero. This complements the on-chart terminal-source/commutator identity. -/
theorem localPositiveParametrixResidual_iterate_eq_zero_outside
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (N j : ℕ)
    (p : (d.centerDomain × positiveSpinors) × positiveTimeDomain) {y : M}
    (hy : ((p.1.1 : M), y) ∉ d.outputDomain) :
    ((fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x))^[j])
      (localPositiveParametrixResidual d K N p) y = 0 := by
  have hs := localPositiveParametrixResidual_iterate_tsupport_subset d hcov K N j
  have hnot : (p, y) ∉ tsupport
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        ‖((fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x))^[j])
          (localPositiveParametrixResidual d K N z.1) z.2‖) :=
    fun hz => hy (d.cutoff_domain (hs hz))
  have hz := image_eq_zero_of_notMem_tsupport hnot
  exact norm_eq_zero.mp hz

#check @localPositiveParametrixResidual_iterate_tsupport_subset
#print axioms localPositiveParametrixResidual_iterate_tsupport_subset
#check @localPositiveParametrixResidual_iterate_eq_zero_outside
#print axioms localPositiveParametrixResidual_iterate_eq_zero_outside

/-- The actual residual and all its raw L-iterates retain the SAME joint
closed cutoff support. No pointwise-vanishing inference about derivatives is used. -/
theorem localNegativeParametrixResidual_iterate_tsupport_subset
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (N j : ℕ) :
    tsupport (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
      ‖((fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x))^[j])
        (localNegativeParametrixResidual d K N z.1) z.2‖) ⊆
      {z | (z.1.1.1, z.2) ∈ tsupport d.cutoff} := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  apply (iterate_bundleOperator_norm_tsupport_subset g A.negativeCovariantDerivative K
    (localNegativeParametrixResidual d K N) j).trans
  apply closure_minimal ?_
    ((isClosed_tsupport d.cutoff).preimage
      (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk continuous_snd))
  intro z hz
  by_contra hout
  have hχ : ∀ᶠ x in 𝓝 z.2, d.cutoff (z.1.1.1, x) = 0 :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hout)
  have hP : ∀ᶠ x in 𝓝 z.2, localNegativeParametrix d K N z.1 x = 0 := by
    filter_upwards [hχ] with x hx
    simp [localNegativeParametrix, localNegativeCutoffCoefficient, hx]
  have hΔ := rawBundleConnLap_eq_zero_of_eventuallyEq_zero g A.negativeCovariantDerivative hP
  have hD : localNegativeParametrixTimeDerivative d K N z.1.1 z.1.2 z.2 = 0 := by
    simp [localNegativeParametrixTimeDerivative, localNegativeCutoffCoefficient, hχ.self_of_nhds]
  have hF : localNegativeParametrixResidual d K N z.1 z.2 = 0 := by
    simp only [localNegativeParametrixResidual, hD, hΔ, hP.self_of_nhds, map_zero, sub_self]
  exact hz (norm_eq_zero.mpr hF)

/-- Outside the retained chart, every finite residual iterate is exactly
zero. This complements the on-chart terminal-source/commutator identity. -/
theorem localNegativeParametrixResidual_iterate_eq_zero_outside
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (N j : ℕ)
    (p : (d.centerDomain × negativeSpinors) × positiveTimeDomain) {y : M}
    (hy : ((p.1.1 : M), y) ∉ d.outputDomain) :
    ((fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x))^[j])
      (localNegativeParametrixResidual d K N p) y = 0 := by
  have hs := localNegativeParametrixResidual_iterate_tsupport_subset d hcov K N j
  have hnot : (p, y) ∉ tsupport
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        ‖((fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x))^[j])
          (localNegativeParametrixResidual d K N z.1) z.2‖) :=
    fun hz => hy (d.cutoff_domain (hs hz))
  have hz := image_eq_zero_of_notMem_tsupport hnot
  exact norm_eq_zero.mp hz

#check @localNegativeParametrixResidual_iterate_tsupport_subset
#print axioms localNegativeParametrixResidual_iterate_tsupport_subset
#check @localNegativeParametrixResidual_iterate_eq_zero_outside
#print axioms localNegativeParametrixResidual_iterate_eq_zero_outside

end IndexTheory.SpinCIndex.ProLocalResidualSupportConsumer
