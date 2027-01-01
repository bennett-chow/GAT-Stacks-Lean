import Continuation.SignatureSmoothTensorRepresentation.Modes
import Continuation.SignatureHodgeRealization.Realization

/-! The native smooth inclusion identifies Hodge and completed resolvent eigenspaces. -/
noncomputable section
open DifferentialGeometry Module.End
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

private theorem smooth_eigenform_resolvent (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {μ : ℝ} (hμ : μ ≠ 0)
    (α : eigenspace (metricHodgeLaplacianTwoForm g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))) :
    smoothFormToAlternatingL2 g 2 α ∈
      eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ := by
  apply mem_eigenspace_iff.mpr
  have h := twoFormCurvatureShiftedResolvent_metricHodgeLaplacian g o α
  rw [mem_eigenspace_iff.mp α.property, ← add_smul, sub_add_cancel, map_smul, map_smul] at h
  calc
    twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2 α) =
        μ • (μ⁻¹ • twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2 α)) := by
      rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
    _ = _ := congrArg (fun w => μ • w) h

/-- A completed resolvent eigenvector has a smooth representative satisfying the actual
differential equation with the canonical shift removed. -/
theorem exists_smooth_hodge_eigenform_of_resolvent_eigenvector (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {μ : ℝ} (hμ : μ ≠ 0)
    (v : eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ) :
    ∃ α : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 α = v ∧
      metricHodgeLaplacianTwoForm g o α =
        (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) • α := by
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  let rate := μ⁻¹ - c
  let w : (tensorL2AlternatingProjection g 2).range := v
  have hr : twoFormCurvatureShiftedResolvent g w = μ • w := mem_eigenspace_iff.mp v.property
  have hg : (w, rate • w) ∈ (hodgeLaplacianTwoFormL2 g).graph := by
    rw [mem_hodgeLaplacianTwoFormL2_graph_iff]
    change twoFormCurvatureShiftedResolvent g ((μ⁻¹ - c) • w + c • w) = w
    rw [← add_smul, sub_add_cancel, map_smul, hr, inv_smul_smul₀ hμ]
  obtain ⟨u, huv, hrate⟩ := (hodgeLaplacianTwoFormL2 g).mem_graph_iff.mp hg
  change (u : (tensorL2AlternatingProjection g 2).range) = w at huv
  change hodgeLaplacianTwoFormL2 g u = rate • w at hrate
  have hmode : hodgeLaplacianTwoFormL2 g u =
      rate • (u : (tensorL2AlternatingProjection g 2).range) := by rw [huv, hrate]
  obtain ⟨α, hα⟩ := exists_smoothForm_of_hodgeMode g u rate hmode
  refine ⟨α, hα.trans huv, (smoothFormToAlternatingL2_injective g 2) ?_⟩
  have hd : (⟨smoothFormToAlternatingL2 g 2 α,
      smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o α⟩ :
      (hodgeLaplacianTwoFormL2 g).domain) = u := Subtype.ext hα
  calc
    _ = hodgeLaplacianTwoFormL2 g u := by
      rw [← hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2 g o α, hd]
    _ = rate • (u : (tensorL2AlternatingProjection g 2).range) := hmode
    _ = smoothFormToAlternatingL2 g 2 (rate • α) := by rw [map_smul, hα]

/-- The forward eigenspace equivalence is induced by the original smooth-to-L² inclusion. -/
def hodgeTwoFormResolventEigenspaceEquiv (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {μ : ℝ} (hμ : μ ≠ 0) :
    eigenspace (metricHodgeLaplacianTwoForm g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
      ≃ₗ[ℝ] eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ := by
  let J := ((smoothFormToAlternatingL2 g 2).comp
    (eigenspace (metricHodgeLaplacianTwoForm g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))).subtype).codRestrict _
        (smooth_eigenform_resolvent g o hμ)
  refine LinearEquiv.ofBijective J ⟨?_, ?_⟩
  · intro α β h
    exact Subtype.ext (smoothFormToAlternatingL2_injective g 2 (congrArg Subtype.val h))
  · intro v
    obtain ⟨α, hα, he⟩ := exists_smooth_hodge_eigenform_of_resolvent_eigenvector g o hμ v
    exact ⟨⟨α, mem_eigenspace_iff.mpr he⟩, Subtype.ext hα⟩

@[simp] theorem hodgeTwoFormResolventEigenspaceEquiv_apply_coe (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {μ : ℝ} (hμ : μ ≠ 0)
    (α : eigenspace (metricHodgeLaplacianTwoForm g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))) :
    (hodgeTwoFormResolventEigenspaceEquiv g o hμ α : (tensorL2AlternatingProjection g 2).range) =
      smoothFormToAlternatingL2 g 2 α := rfl

@[simp] theorem hodgeTwoFormResolventEigenspaceEquiv_symm_toL2 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {μ : ℝ} (hμ : μ ≠ 0)
    (v : eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ) :
    smoothFormToAlternatingL2 g 2 ((hodgeTwoFormResolventEigenspaceEquiv g o hμ).symm v) = v :=
  congrArg Subtype.val ((hodgeTwoFormResolventEigenspaceEquiv g o hμ).apply_symm_apply v)

end IndexTheory.Analysis
