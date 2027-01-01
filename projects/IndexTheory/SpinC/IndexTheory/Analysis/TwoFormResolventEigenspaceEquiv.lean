import IndexTheory.Analysis.TwoFormCurvatureEigenformRegularity
import IndexTheory.Hodge.HodgeLaplacianTwoFormEigenspaces

/-! # Smooth and completed eigenspaces of the two-form Hodge Laplacian -/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

private theorem smooth_eigenform_resolvent
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0)
    (α : eigenspace (metricHodgeLaplacianTwoForm g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))) :
    smoothFormToAlternatingL2 g 2 α ∈
      eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ := by
  apply mem_eigenspace_iff.mpr
  have h := twoFormCurvatureShiftedResolvent_smoothForm g o α
  rw [mem_eigenspace_iff.mp α.property, ← add_smul, sub_add_cancel,
    map_smul, map_smul] at h
  calc
    twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2 α) =
        μ • (μ⁻¹ • twoFormCurvatureShiftedResolvent g
          (smoothFormToAlternatingL2 g 2 α)) := by
      rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
    _ = μ • smoothFormToAlternatingL2 g 2 α := congrArg (fun u => μ • u) h

/-- The canonical L² inclusion identifies the smooth differential eigenspace
with the corresponding eigenspace of the actual completed curvature resolvent. -/
def hodgeTwoFormResolventEigenspaceEquiv
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0) :
    eigenspace (metricHodgeLaplacianTwoForm g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) ≃ₗ[ℝ]
      eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ := by
  let J := ((smoothFormToAlternatingL2 g 2).comp
    (eigenspace (metricHodgeLaplacianTwoForm g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))).subtype).codRestrict _
        (smooth_eigenform_resolvent g o hμ)
  refine LinearEquiv.ofBijective J ⟨?_, ?_⟩
  · intro α β h
    apply Subtype.ext
    exact smoothFormToAlternatingL2_injective g 2 (congrArg Subtype.val h)
  · intro f
    obtain ⟨α, hα, he⟩ := exists_smooth_hodge_eigenform_of_resolvent_eigenvector g o
      f μ (mem_eigenspace_iff.mp f.property)
    refine ⟨⟨α, mem_eigenspace_iff.mpr he⟩, ?_⟩
    exact Subtype.ext hα

/-- The forward eigenspace equivalence is the original smooth-to-L² map. -/
@[simp] theorem hodgeTwoFormResolventEigenspaceEquiv_apply_coe
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0)
    (α : eigenspace (metricHodgeLaplacianTwoForm g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))) :
    (hodgeTwoFormResolventEigenspaceEquiv g o hμ α :
      (tensorL2AlternatingProjection g 2).range) = smoothFormToAlternatingL2 g 2 α := rfl

/-- The inverse returns a smooth eigenform representing the original completed
vector, rather than an unrelated smooth eigenvector. -/
@[simp] theorem hodgeTwoFormResolventEigenspaceEquiv_symm_toL2
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0)
    (f : eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ) :
    smoothFormToAlternatingL2 g 2
      ((hodgeTwoFormResolventEigenspaceEquiv g o hμ).symm f) = f := by
  exact congrArg Subtype.val
    ((hodgeTwoFormResolventEigenspaceEquiv g o hμ).apply_symm_apply f)

end IndexTheory.Analysis
