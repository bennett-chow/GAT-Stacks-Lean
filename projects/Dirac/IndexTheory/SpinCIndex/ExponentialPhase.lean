import IndexTheory.SpinCIndex.ExponentialFrame
import DifferentialGeometry.Geometry.Exponential.BranchEnergy
import DifferentialGeometry.Geometry.Comparison.Volume.RadialTransport

/-!
# The actual phase and gradient in the prescribed exponential chart

The phase is the original intrinsic branch energy. Its chart formula retains
the supplied tangent frame, and the Euclidean squared-norm formula requires
that frame to be an isometry. The gradient is the actual radial chart velocity.
The conclusions hold on the genuine branch domain, without asserting smooth
dependence on a moving center or identifying the phase with global distance.
-/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

section IntrinsicMetricNorm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The same branch energy is half the original metric square of the supplied
frame vector, on the actual chart source. -/
theorem branchEnergy_exponentialChartInFrame
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) {v : E}
    (hv : v ∈ (exponentialChartInFrame B f).source) :
    branchEnergy g B (exponentialChartInFrame B f v) =
      (1 / 2 : ℝ) * g.inner p (f v) (f v) := by
  rw [exponentialChartInFrame_eq_exp B f hv]
  exact branchEnergy_exp B (by simpa only [exponentialChartInFrame_source, mem_preimage] using hv)

/-- For an isometric supplied frame the actual phase is the Euclidean
half squared norm; this does not change the chart or phase definition. -/
theorem branchEnergy_exponentialChartInFrame_of_isometry
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (hf : Isometry f) {v : E}
    (hv : v ∈ (exponentialChartInFrame B f).source) :
    branchEnergy g B (exponentialChartInFrame B f v) = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  rw [branchEnergy_exponentialChartInFrame B f hv, ← hEnorm.inner_eq,
    real_inner_self_eq_norm_sq, hf.norm_map_of_map_zero (map_zero f)]

/-- The branch-energy function is nonnegative, even for its totalized inverse
extension; no distance interpretation outside the branch is asserted. -/
theorem branchEnergy_nonneg
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p) (q : M) :
    0 ≤ branchEnergy g B q := by
  change 0 ≤ (1 / 2 : ℝ) * g.inner p
    ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv q))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv q))
  exact mul_nonneg (by norm_num) (metric_inner_self_nonneg g p _)

/-- The original phase is smooth on the exact target of the prescribed chart. -/
theorem contMDiffOn_branchEnergy_exponentialChartInFrame
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (branchEnergy g B) (exponentialChartInFrame B f).target := by
  rw [exponentialChartInFrame_target]
  exact contMDiffOn_branchEnergy B

/-- The same intrinsic phase satisfies the eikonal equation on the genuine
chart target in the original metric. -/
theorem exponentialChartInFrame_eikonal
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) {q : M}
    (hq : q ∈ (exponentialChartInFrame B f).target) :
    g.inner q (gradientFun g (branchEnergy g B) q) (gradientFun g (branchEnergy g B) q) =
      2 * branchEnergy g B q := by
  rw [exponentialChartInFrame_target] at hq
  exact branchEnergy_eikonal B hq

/-- The original phase gradient is the actual radial coordinate field in the
same prescribed chart; both sides lie at the same chart point. -/
theorem exponentialChartInFrame_gradient
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) {v : E}
    (hv : v ∈ (exponentialChartInFrame B f).source) :
    gradientFun g (branchEnergy g B) (exponentialChartInFrame B f v) =
      coordinateVectorField (exponentialChartInFrame B f) v (exponentialChartInFrame B f v) := by
  have hv' : tangentSpaceModelContinuousLinearEquiv (I := I) p (f v) ∈ B.hom.source := by
    simpa only [exponentialChartInFrame_source, mem_preimage] using hv
  have hgrad := grad_branchEnergy B hv'
  have ht : (1 : ℝ) • v ∈ (exponentialChartInFrame B f).source := by simpa only [one_smul] using hv
  have heq := exponentialChartInFrame_axis_eventuallyEq B f v ht
  have hvel := coordinateVectorField_axis_velocity (exponentialChartInFrame B f) v ht
  rw [heq.mfderiv_eq] at hvel
  rw [← exponentialChartInFrame_eq_exp B f hv] at hgrad
  change (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic g hEnorm p (f v)) 1 (1 : ℝ) : E) =
    coordinateVectorField (exponentialChartInFrame B f) v
      (exponentialChartInFrame B f ((1 : ℝ) • v)) at hvel
  rw [one_smul] at hvel
  exact hgrad.trans hvel

/-- Differentiating a scalar function along the same radial chart curve at
time one is differentiation in the actual phase-gradient direction. -/
theorem hasDerivAt_comp_exponentialChartInFrame
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) {v : E}
    (hv : v ∈ (exponentialChartInFrame B f).source)
    {a : M → ℝ}
    (ha : MDifferentiableAt I 𝓘(ℝ, ℝ) a (exponentialChartInFrame B f v)) :
    HasDerivAt (fun t : ℝ => a (exponentialChartInFrame B f (t • v)))
      (g.inner (exponentialChartInFrame B f v)
        (gradientFun g a (exponentialChartInFrame B f v))
        (gradientFun g (branchEnergy g B) (exponentialChartInFrame B f v))) 1 := by
  have hv' : tangentSpaceModelContinuousLinearEquiv (I := I) p (f v) ∈ B.hom.source := by
    simpa only [exponentialChartInFrame_source, mem_preimage] using hv
  have ha' : MDifferentiableAt I 𝓘(ℝ, ℝ) a (expMapIntrinsic g hEnorm p (f v)) := by
    rwa [exponentialChartInFrame_eq_exp B f hv] at ha
  have h := hasDerivAt_comp_intrinsicGeodesic B hv' ha'
  rw [← exponentialChartInFrame_eq_exp B f hv] at h
  apply h.congr_of_eventuallyEq
  have ht : (1 : ℝ) • v ∈ (exponentialChartInFrame B f).source := by simpa only [one_smul] using hv
  filter_upwards [exponentialChartInFrame_axis_eventuallyEq B f v ht] with t hcurve
  exact congrArg a hcurve

end IntrinsicMetricNorm
end IndexTheory.SpinCIndex
