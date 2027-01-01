import Continuation.SignatureCurvaturePotential.Potential
import Continuation.DeterminantCurvature.Tensor.Exterior.DifferentialForm

/-! # Smooth action of the two-form curvature potential -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Pointwise action of the metric curvature potential on smooth two-forms. -/
def smoothTwoFormCurvaturePotential (g : SmoothRiemannianMetric I M) :
    DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2 where
  toFun α := ⟨fun x => metricTwoFormCurvaturePotential g x (α x),
    (metricTwoFormCurvaturePotential g).contMDiff.clm_bundle_apply α.contMDiff⟩
  map_add' α β := by
    apply ContMDiffSection.ext
    intro x
    change metricTwoFormCurvaturePotential g x (α x + β x) = _
    exact map_add _ _ _
  map_smul' c α := by
    apply ContMDiffSection.ext
    intro x
    change metricTwoFormCurvaturePotential g x (c • α x) = _
    exact map_smul _ _ _

@[simp] theorem smoothTwoFormCurvaturePotential_apply
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2) (x : M) :
    smoothTwoFormCurvaturePotential g α x =
      metricTwoFormCurvaturePotential g x (α x) := rfl

end IndexTheory
