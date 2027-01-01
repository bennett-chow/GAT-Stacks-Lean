import Continuation.SignatureHodgePositivity.FormalAdjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Positivity and orthogonality of the actual Hodge eigenforms -/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M]

/-- Every eigenvalue of the actual smooth two-form Hodge Laplacian on a closed
oriented four-manifold is nonnegative, by its geometric energy identity. -/
theorem metricHodgeLaplacianTwoForm_eigenvalue_nonneg
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (metricHodgeLaplacianTwoForm g o) μ) : 0 ≤ μ := by
  obtain ⟨α, hα⟩ := hμ.exists_hasEigenvector
  have hpos : 0 < metricFormL2Inner g α α := by
    apply lt_of_le_of_ne (metricFormL2Inner_self_nonneg g α)
    intro h
    exact hα.2 ((metricFormL2Inner_self_eq_zero g α).mp h.symm)
  have h := metricHodgeLaplacianTwoForm_energy g o α
  rw [hα.apply_eq_smul, metricFormL2Inner_smul_left] at h
  have hd := metricFormL2Inner_self_nonneg g (DifferentialForm.exteriorDerivative α)
  have hδ := metricFormL2Inner_self_nonneg g (metricCodifferentialTwoForm g o α)
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ μ * metricFormL2Inner g α α) hpos

/-- Negative real numbers have zero smooth Hodge eigenspace. -/
theorem metricHodgeLaplacianTwoForm_eigenspace_eq_bot_of_neg
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ < 0) : eigenspace (metricHodgeLaplacianTwoForm g o) μ = ⊥ := by
  by_contra h
  exact (not_le_of_gt hμ) (metricHodgeLaplacianTwoForm_eigenvalue_nonneg g o h)

/-- Distinct eigenspaces of the actual Hodge Laplacian are orthogonal for the
canonical integrated exterior metric. -/
theorem metricHodgeLaplacianTwoForm_eigenspaces_orthogonal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ ν : ℝ} (hne : μ ≠ ν) (α β : DifferentialForm I M 2)
    (hα : α ∈ eigenspace (metricHodgeLaplacianTwoForm g o) μ)
    (hβ : β ∈ eigenspace (metricHodgeLaplacianTwoForm g o) ν) :
    metricFormL2Inner g α β = 0 := by
  have h := metricHodgeLaplacianTwoForm_symmetric g o α β
  rw [mem_eigenspace_iff.mp hα, mem_eigenspace_iff.mp hβ,
    metricFormL2Inner_smul_left, metricFormL2Inner_smul_right] at h
  have he : (μ - ν) * metricFormL2Inner g α β = 0 := by linarith
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)

end IndexTheory
