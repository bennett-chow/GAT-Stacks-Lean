import Continuation.SignatureExteriorEnergy.WedgeIntegral
import Continuation.SignatureFormCalculus.All
import Continuation.SignatureSmoothHodge.Laplacian

/-! Formal adjunction and smooth Hodge energy for the original exterior pairings. -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff DifferentialForm

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [BoundarylessManifold I M] [CompactSpace M]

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
  have hd : exteriorDerivative (α ∧ metricHodgeStarTwoForm g o β) =
      (exteriorDerivative α ∧ metricHodgeStarTwoForm g o β) +
        -(α ∧ exteriorDerivative (metricHodgeStarTwoForm g o β)) := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    change _ = ((exteriorDerivative α ∧ metricHodgeStarTwoForm g o β) x) v +
      -((α ∧ exteriorDerivative (metricHodgeStarTwoForm g o β)) x) v
    have h := exteriorDerivative_wedge_apply α (metricHodgeStarTwoForm g o β) x v
    simpa only [Fin.cast_refl, Function.comp_id, pow_one, neg_one_smul] using h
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
  have hd : exteriorDerivative (α ∧ metricHodgeStarThreeForm g o β) =
      (exteriorDerivative α ∧ metricHodgeStarThreeForm g o β) +
        (α ∧ exteriorDerivative (metricHodgeStarThreeForm g o β)) := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    change _ = ((exteriorDerivative α ∧ metricHodgeStarThreeForm g o β) x) v +
      ((α ∧ exteriorDerivative (metricHodgeStarThreeForm g o β)) x) v
    have h := exteriorDerivative_wedge_apply α (metricHodgeStarThreeForm g o β) x v
    simpa only [Fin.cast_refl, Function.comp_id, neg_one_sq, one_smul] using h
  have hs : (α ∧ metricHodgeStarTwoForm g o (metricCodifferentialThreeForm g o β)) =
      -(α ∧ exteriorDerivative (metricHodgeStarThreeForm g o β)) := by
    rw [metricHodgeStarTwoForm_codifferential]
    let η := exteriorDerivative (metricHodgeStarThreeForm g o β)
    calc
      (α ∧ -η) = (α ∧ ((-1 : ℝ) • η)) :=
        congrArg (wedge α) (neg_one_smul ℝ η).symm
      _ = (-1 : ℝ) • (α ∧ η) := wedge_smul α (-1) η
      _ = -(α ∧ η) := neg_one_smul ℝ (wedge α η)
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
