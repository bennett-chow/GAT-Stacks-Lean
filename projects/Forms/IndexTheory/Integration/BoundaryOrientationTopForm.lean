import IndexTheory.Integration.BoundaryVolumeForm
import IndexTheory.Integration.TopFormDensity

/-! # Reading boundary orientation from any positive ambient top form -/

noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n+1)) M] [IsManifold (𝓡∂ (n+1)) ∞ M]

/-- A positive scalar multiple of metric volume gives the same outward-first
basis test. Positivity is explicit here; a canonical constructed form must
supply it before using this general change-of-volume-form rule. -/
theorem boundaryOrientation_basis_iff_of_positive_topFormDensity
    (g : SmoothRiemannianMetric (𝓡∂ (n+1)) M)
    (o : ManifoldOrientation (𝓡∂ (n+1)) M (n+1))
    (α : DifferentialForm (𝓡∂ (n+1)) M (n+1))
    (x : BoundaryManifold (𝓡∂ (n+1)) M)
    (hα : 0 < topFormDensity g o α x.val)
    (b : Basis (Fin n) ℝ
      (TangentSpace (HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))) x)) :
    b.orientation = (boundaryOrientation g o).orientation x ↔
      0 < α x.val (Fin.cons (outwardNormal g x)
        (fun i => boundaryInclusionMfderiv x (b i))) := by
  rw [boundaryOrientation_basis_iff]
  rw [eq_topFormDensity_smul g o α x.val]
  change (0 < metricVolumeFormAt g o x.val _) ↔
    0 < topFormDensity g o α x.val * metricVolumeFormAt g o x.val _
  exact (mul_pos_iff_of_pos_left hα).symm

end IndexTheory
