import Continuation.SignatureRoughLaplacian.MetricTrace
import Continuation.SignatureCurvaturePotential.FreezeField
import Continuation.SignatureCurvaturePotential.InnerRegularity
/-! Original coordinate and metric-trace producers, retained on native bundles. -/
noncomputable section
open Bundle Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

open DifferentialGeometry.Geometry.Curvature

/-- Metric trace preserves the actual regularity of the original tensor section. -/
theorem contMDiffAt_metricTraceFirstTwo0STensor {m : WithTop ℕ∞} [ENat.LEInfty m]
    {s : ℕ} {x₀ : M} (g : SmoothRiemannianMetric I M)
    (A : ∀ x : M, Tensor0SSpace (s + 2) I x)
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel (s + 2) ℝ E)) m
      (fun x => TotalSpace.mk' (Tensor0SModel (s + 2) ℝ E) x (A x)) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) m
      (fun x => TotalSpace.mk' (Tensor0SModel s ℝ E) x
        (metricTraceFirstTwo0STensor g (A x))) x₀ := by
  have hm : m ≤ ∞ := ENat.LEInfty.out
  have : IsManifold I (m + 1) M := IsManifold.of_le (n := ∞)
    (calc m + 1 ≤ ∞ + 1 := add_le_add hm le_rfl
          _ = ∞ := ENat.coe_top_add_one)
  apply (DifferentialGeometry.TensorMultilinear.contMDiffAt_section_iff_apply _).mpr
  intro v hv
  have hf := contMDiffAt_freezeFirstTwo0S A hA v hv
  have hg := ((metricTensorField g).contMDiff x₀).of_le hm
  have hi := contMDiffAt_inner0S g (metricTensorField g)
    (fun x => freezeFirstTwo0S (A x) (fun i => v i x)) hg hf
  refine hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp only [metricTraceFirstTwo0STensor_apply, metricTraceFirstTwo0SAt,
    metricTracePair0SAt, metricTensor0S_eq_metricTensorField]

end DifferentialGeometry.Geometry.Operator
