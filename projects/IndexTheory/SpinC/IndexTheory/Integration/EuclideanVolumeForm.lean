import IndexTheory.Topology.ModelOrientation
import IndexTheory.Algebra.ContinuousDeterminant
import IndexTheory.Tensor.ModelForms
import IndexTheory.Integration.MetricVolumeForm
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # Euclidean metric volume is the constant oriented determinant -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology

namespace IndexTheory
open DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {n : ℕ}

/-- Euclidean metric volume is the constant determinant form of any positively
oriented orthonormal basis. -/
theorem metricVolumeForm_euclidean (b : OrthonormalBasis (Fin n) ℝ E) :
    metricVolumeForm euclideanMetric
      (ManifoldOrientation.modelSpace b.toBasis.orientation
        (by simpa using finrank_eq_card_basis b.toBasis)) =
      DifferentialForm.constant b.toBasis.continuousDet := by
  let o := ManifoldOrientation.modelSpace b.toBasis.orientation
    (by simpa using finrank_eq_card_basis b.toBasis)
  change metricVolumeForm euclideanMetric o = DifferentialForm.constant b.toBasis.continuousDet
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [(metricVolumeForm euclideanMetric o x).toAlternatingMap.eq_smul_basis_det b.toBasis]
  have h : metricVolumeForm euclideanMetric
      (ManifoldOrientation.modelSpace b.toBasis.orientation
        (by simpa using finrank_eq_card_basis b.toBasis)) x b = 1 := by
    rw [metricVolumeForm_apply]
    apply metricVolumeFormAt_apply_basis _ _ _ b.toBasis
    · intro i j
      exact b.inner_eq_ite i j
    · rfl
  change metricVolumeForm euclideanMetric o x b • b.toBasis.det = b.toBasis.det
  rw [h, one_smul]

end IndexTheory
