import IndexTheory.Analysis.FormCodifferentialAdjoint
import IndexTheory.Geometry.HodgeLaplacian

/-! # The genuine Hodge energy and harmonic equations in every degree

All identities concern the existing exterior derivative and the geometric
negative-trace codifferential. Degree zero has its own endpoint formula; no
negative form degree is encoded by natural-number subtraction.
-/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The actual metric codifferential squares to zero in every successor degree. -/
theorem metricCodifferential_sq (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M (k + 1 + 1)) :
    metricCodifferential g k (metricCodifferential g (k + 1) α) = 0 := by
  apply (metricFormL2Inner_self_eq_zero g _).mp
  rw [← metricFormL2Inner_exteriorDerivative, ← metricFormL2Inner_exteriorDerivative,
    exteriorDerivative_sq, metricFormL2Inner_zero_left]

/-- Exact and coexact forms are orthogonal for the actual exterior L² pairing. -/
theorem metricFormL2Inner_exteriorDerivative_metricCodifferential_eq_zero
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1 + 1)) :
    metricFormL2Inner g (exteriorDerivative α) (metricCodifferential g (k + 1) β) = 0 := by
  rw [metricFormL2Inner_exteriorDerivative, metricCodifferential_sq,
    metricFormL2Inner_zero_right]

/-- The degree-zero Hodge pairing has only the exterior-derivative term. -/
theorem metricHodgeLaplacian_zero_pairing (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 0) :
    metricFormL2Inner g (metricHodgeLaplacian g 0 α) β =
      metricFormL2Inner g (exteriorDerivative α) (exteriorDerivative β) := by
  rw [metricHodgeLaplacian_zero_apply, metricFormL2Inner_symm,
    ← metricFormL2Inner_exteriorDerivative, metricFormL2Inner_symm]

/-- The actual Hodge pairing is the sum of derivative and codifferential pairings. -/
theorem metricHodgeLaplacian_succ_pairing (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α β : DifferentialForm I M (k + 1)) :
    metricFormL2Inner g (metricHodgeLaplacian g (k + 1) α) β =
      metricFormL2Inner g (metricCodifferential g k α) (metricCodifferential g k β) +
      metricFormL2Inner g (exteriorDerivative α) (exteriorDerivative β) := by
  rw [metricHodgeLaplacian_succ_apply, metricFormL2Inner_add_left,
    metricFormL2Inner_exteriorDerivative]
  congr 1
  calc
    _ = metricFormL2Inner g β (metricCodifferential g (k + 1)
      (exteriorDerivative α)) := metricFormL2Inner_symm g _ _
    _ = metricFormL2Inner g (exteriorDerivative β) (exteriorDerivative α) :=
      (metricFormL2Inner_exteriorDerivative g (k + 1) β (exteriorDerivative α)).symm
    _ = _ := metricFormL2Inner_symm g _ _

/-- The actual Hodge Laplacian has its nonnegative sum-of-squares energy. -/
theorem metricHodgeLaplacian_succ_energy (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M (k + 1)) :
    metricFormL2Inner g (metricHodgeLaplacian g (k + 1) α) α =
      metricFormL2Inner g (metricCodifferential g k α) (metricCodifferential g k α) +
      metricFormL2Inner g (exteriorDerivative α) (exteriorDerivative α) :=
  metricHodgeLaplacian_succ_pairing g k α α

/-- The actual differential Hodge Laplacian is symmetric in every degree. -/
theorem metricHodgeLaplacian_symmetric (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α β : DifferentialForm I M k) :
    metricFormL2Inner g (metricHodgeLaplacian g k α) β =
      metricFormL2Inner g α (metricHodgeLaplacian g k β) := by
  cases k with
  | zero =>
    rw [metricFormL2Inner_symm g α, metricHodgeLaplacian_zero_pairing,
      metricHodgeLaplacian_zero_pairing]
    exact metricFormL2Inner_symm g _ _
  | succ k =>
    rw [metricFormL2Inner_symm g α, metricHodgeLaplacian_succ_pairing,
      metricHodgeLaplacian_succ_pairing]
    congr 1 <;> exact metricFormL2Inner_symm g _ _

/-- Harmonic functions are precisely closed zero-forms, without connectedness. -/
theorem metricHodgeLaplacian_zero_eq_zero_iff (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 0) :
    metricHodgeLaplacian g 0 α = 0 ↔ exteriorDerivative α = 0 := by
  constructor
  · intro h
    have he := metricHodgeLaplacian_zero_pairing g α α
    rw [h, metricFormL2Inner_zero_left] at he
    exact (metricFormL2Inner_self_eq_zero g _).mp he.symm
  · intro h
    rw [metricHodgeLaplacian_zero_apply, h, map_zero]

/-- A positive-degree form is harmonic precisely when it is closed and coclosed. -/
theorem metricHodgeLaplacian_succ_eq_zero_iff (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M (k + 1)) :
    metricHodgeLaplacian g (k + 1) α = 0 ↔
      And (exteriorDerivative α = 0) (metricCodifferential g k α = 0) := by
  constructor
  · intro h
    have he := metricHodgeLaplacian_succ_energy g k α
    rw [h, metricFormL2Inner_zero_left] at he
    have hd := metricFormL2Inner_self_nonneg g (exteriorDerivative α)
    have hδ := metricFormL2Inner_self_nonneg g (metricCodifferential g k α)
    exact ⟨(metricFormL2Inner_self_eq_zero g _).mp (by linarith),
      (metricFormL2Inner_self_eq_zero g _).mp (by linarith)⟩
  · rintro ⟨hd, hδ⟩
    rw [metricHodgeLaplacian_succ_apply, hd, hδ, map_zero, add_zero]
    exact (exteriorDerivativeLinearMap k).map_zero

/-- Every actual smooth harmonic form is closed, including degree zero. -/
theorem exteriorDerivative_eq_zero_of_metricHodgeLaplacian_eq_zero
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k)
    (hα : metricHodgeLaplacian g k α = 0) : exteriorDerivative α = 0 := by
  cases k with
  | zero => exact (metricHodgeLaplacian_zero_eq_zero_iff g α).mp hα
  | succ k => exact ((metricHodgeLaplacian_succ_eq_zero_iff g k α).mp hα).1

end IndexTheory
