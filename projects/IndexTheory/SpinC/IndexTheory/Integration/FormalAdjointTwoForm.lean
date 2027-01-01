import IndexTheory.Integration.MetricFormL2Pairing
import IndexTheory.Geometry.HodgeLaplacianTwoForm
import IndexTheory.Integration.ClosedStokes
import DifferentialGeometry.Tensor.Exterior.Leibniz

noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff DifferentialForm

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [I.Boundaryless] [CompactSpace M]

/-- The metric codifferential on two-forms is the formal adjoint of the exterior
 derivative for the canonical exterior L² pairing. -/
theorem metricCodifferentialTwoForm_formalAdjoint
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (β : DifferentialForm I M 2) :
    metricFormL2Inner g (exteriorDerivative α) β =
      metricFormL2Inner g α (metricCodifferentialTwoForm g o β) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  have h := integralTopForm_exteriorDerivative_eq_zero g o (α ∧ metricHodgeStarTwoForm g o β)
  have hd := exteriorDerivative_wedge α (metricHodgeStarTwoForm g o β)
  have h₁ : finCongr (Nat.add_assoc 1 2 1) = Equiv.refl (Fin 4) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 1) (p := 1) (n := 2) = Equiv.refl (Fin 4) := by
    ext i; rfl
  simp only [h₁, h₂, reindex_refl, pow_one, neg_one_smul] at hd
  rw [hd, integralTopForm_add_of_compactSpace, integralTopForm_neg,
    integralTopForm_wedge_metricHodgeStarTwoForm, ← metricHodgeStarOneForm_codifferential,
    integralTopForm_wedge_metricHodgeStarOneForm] at h
  linarith

/-- The metric codifferential on three-forms is the formal adjoint of the exterior
 derivative for the canonical exterior L² pairing. -/
theorem metricCodifferentialThreeForm_formalAdjoint
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (β : DifferentialForm I M 3) :
    metricFormL2Inner g (exteriorDerivative α) β =
      metricFormL2Inner g α (metricCodifferentialThreeForm g o β) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  have h := integralTopForm_exteriorDerivative_eq_zero g o (α ∧ metricHodgeStarThreeForm g o β)
  have hd := exteriorDerivative_wedge α (metricHodgeStarThreeForm g o β)
  have h₁ : finCongr (Nat.add_assoc 2 1 1) = Equiv.refl (Fin 4) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 2) (p := 1) (n := 1) = Equiv.refl (Fin 4) := by
    ext i; rfl
  simp only [h₁, h₂, reindex_refl, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul] at hd
  have hs : (α ∧ metricHodgeStarTwoForm g o (metricCodifferentialThreeForm g o β)) =
      -(α ∧ exteriorDerivative (metricHodgeStarThreeForm g o β)) := by
    rw [metricHodgeStarTwoForm_codifferential]
    change (α ∧ ((-1 : ℝ) • _)) = (-1 : ℝ) • _
    exact wedge_smul _ _ _
  rw [hd, integralTopForm_add_of_compactSpace, integralTopForm_wedge_metricHodgeStarThreeForm] at h
  rw [← integralTopForm_wedge_metricHodgeStarTwoForm g o α, hs, integralTopForm_neg]
  linarith

/-- Exact and coexact smooth two-forms are orthogonal. -/
theorem metricFormL2Inner_exteriorDerivative_codifferential_eq_zero
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (β : DifferentialForm I M 3) :
    metricFormL2Inner g (exteriorDerivative α) (metricCodifferentialThreeForm g o β) = 0 := by
  rw [metricCodifferentialTwoForm_formalAdjoint, metricCodifferentialTwoForm_threeForm,
    metricFormL2Inner_zero_right]

/-- Integration by parts for the actual Hodge Laplacian. -/
theorem metricHodgeLaplacianTwoForm_pairing
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 2) :
    metricFormL2Inner g (metricHodgeLaplacianTwoForm g o α) β =
      metricFormL2Inner g (metricCodifferentialTwoForm g o α) (metricCodifferentialTwoForm g o β) +
      metricFormL2Inner g (exteriorDerivative α) (exteriorDerivative β) := by
  rw [metricHodgeLaplacianTwoForm_apply, metricFormL2Inner_add_left,
    metricCodifferentialTwoForm_formalAdjoint, metricFormL2Inner_symm g
      (metricCodifferentialThreeForm g o (exteriorDerivative α)) β,
    ← metricCodifferentialThreeForm_formalAdjoint,
    metricFormL2Inner_symm g (exteriorDerivative β) (exteriorDerivative α)]

/-- The actual Hodge Laplacian has the sum-of-squares energy identity. -/
theorem metricHodgeLaplacianTwoForm_energy
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricFormL2Inner g (metricHodgeLaplacianTwoForm g o α) α =
      metricFormL2Inner g (metricCodifferentialTwoForm g o α) (metricCodifferentialTwoForm g o α) +
      metricFormL2Inner g (exteriorDerivative α) (exteriorDerivative α) :=
  metricHodgeLaplacianTwoForm_pairing g o α α

/-- The actual Hodge Laplacian is symmetric for the canonical exterior L² pairing. -/
theorem metricHodgeLaplacianTwoForm_symmetric
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 2) :
    metricFormL2Inner g (metricHodgeLaplacianTwoForm g o α) β =
      metricFormL2Inner g α (metricHodgeLaplacianTwoForm g o β) := by
  rw [metricFormL2Inner_symm g α, metricHodgeLaplacianTwoForm_pairing,
    metricHodgeLaplacianTwoForm_pairing]
  congr 1 <;> exact metricFormL2Inner_symm g _ _

/-- A smooth two-form is harmonic exactly when it is closed and coclosed. -/
theorem metricHodgeLaplacianTwoForm_eq_zero_iff
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o α = 0 ↔
      And (exteriorDerivative α = 0) (metricCodifferentialTwoForm g o α = 0) := by
  constructor
  · intro h
    have he := metricHodgeLaplacianTwoForm_energy g o α
    rw [h, metricFormL2Inner_zero_left] at he
    have hd := metricFormL2Inner_self_nonneg g (exteriorDerivative α)
    have hδ := metricFormL2Inner_self_nonneg g (metricCodifferentialTwoForm g o α)
    exact ⟨(metricFormL2Inner_self_eq_zero g _).mp (by linarith),
      (metricFormL2Inner_self_eq_zero g _).mp (by linarith)⟩
  · rintro ⟨hd, hδ⟩
    rw [metricHodgeLaplacianTwoForm_apply, hd, hδ, _root_.map_zero, add_zero]
    exact (exteriorDerivativeLinearMap 1).map_zero

end IndexTheory
