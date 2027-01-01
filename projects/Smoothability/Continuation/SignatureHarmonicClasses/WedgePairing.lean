import Continuation.SignatureUnifiedDeRham.DeRhamClassLaws
import Continuation.SignatureHodgePositivity.FormalAdjoint
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The integrated wedge pairing on actual de Rham cohomology -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff DifferentialForm

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M]


private def twoFormWedgePairing (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2 →ₗ[ℝ] ℝ where
  toFun α :=
    { toFun := fun β => metricFormL2Inner g α (metricHodgeStarTwoForm g o β)
      map_add' := by
        intro β γ
        rw [map_add, metricFormL2Inner_add_right]
      map_smul' := by
        intro c β
        rw [map_smul, metricFormL2Inner_smul_right]
        rfl }
  map_add' := by
    intro α β
    apply LinearMap.ext
    intro γ
    exact metricFormL2Inner_add_left g α β (metricHodgeStarTwoForm g o γ)
  map_smul' := by
    intro c α
    apply LinearMap.ext
    intro β
    exact metricFormL2Inner_smul_left g c α (metricHodgeStarTwoForm g o β)

private def closedTwoFormPairing (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker →ₗ[ℝ]
      (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker →ₗ[ℝ] ℝ :=
  (twoFormWedgePairing g o).compl₁₂
    (exteriorDerivativeLinearMap 2).ker.subtype (exteriorDerivativeLinearMap 2).ker.subtype

private theorem closedTwoFormPairing_symm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker) :
    closedTwoFormPairing g o α β = closedTwoFormPairing g o β α := by
  change metricFormL2Inner g α (metricHodgeStarTwoForm g o β) =
    metricFormL2Inner g β (metricHodgeStarTwoForm g o α)
  rw [← metricFormL2Inner_hodgeStarTwoForm g o α (metricHodgeStarTwoForm g o β),
    metricHodgeStarTwoForm_apply_twice, metricFormL2Inner_symm]

private theorem closedTwoFormPairing_ker (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    (closedFormToDeRham (I := I) (M := M) 2).ker ≤ (closedTwoFormPairing g o).ker := by
  intro α hα
  apply LinearMap.ext
  intro β
  obtain ⟨γ, hγ⟩ := (closedFormToDeRham_eq_iff 1 α 0).mp (by simpa using hα)
  have he : exteriorDerivative γ = (α : DifferentialForm I M 2) := by simpa using hγ
  change metricFormL2Inner g α (metricHodgeStarTwoForm g o β) = 0
  rw [← he, metricCodifferentialTwoForm_formalAdjoint,
    metricCodifferentialTwoForm_hodgeStar]
  have hb : exteriorDerivative (β : DifferentialForm I M 2) = 0 := β.property
  rw [hb, map_zero, neg_zero, metricFormL2Inner_zero_right]

private theorem closedTwoFormPairing_flip_ker (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    (closedFormToDeRham (I := I) (M := M) 2).ker ≤ (closedTwoFormPairing g o).flip.ker := by
  intro α hα
  apply LinearMap.ext
  intro β
  change closedTwoFormPairing g o β α = 0
  rw [closedTwoFormPairing_symm]
  exact congrArg (fun f => f β) (closedTwoFormPairing_ker g o hα)

/-- The integrated wedge pairing on the existing second de Rham cohomology.
Exact forms vanish by geometric Stokes, so both arguments descend. -/
def deRhamTwoFormPairing (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    deRhamCohomology (IM := I) (M := M) 2 →ₗ[ℝ]
      deRhamCohomology (IM := I) (M := M) 2 →ₗ[ℝ] ℝ :=
  let π := closedFormToDeRham (I := I) (M := M) 2
  let e := π.quotKerEquivOfSurjective (closedFormToDeRham_surjective 2)
  ((closedTwoFormPairing g o).liftQ₂ π.ker π.ker
    (closedTwoFormPairing_ker g o) (closedTwoFormPairing_flip_ker g o)).compl₁₂
      e.symm.toLinearMap e.symm.toLinearMap

/-- Evaluation on actual closed forms agrees with their integrated wedge. -/
theorem deRhamTwoFormPairing_closed (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos
      (by rw [o.dimension_eq]; norm_num)
    deRhamTwoFormPairing g o (closedFormToDeRham 2 α) (closedFormToDeRham 2 β) =
      integralTopForm g o ((α : DifferentialForm I M 2) ∧ (β : DifferentialForm I M 2)) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  simp only [deRhamTwoFormPairing, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply,
    LinearMap.liftQ₂_mk]
  exact (integralTopForm_wedge_twoForm g o α β).symm

/-- The degree-two de Rham pairing is symmetric. -/
theorem deRhamTwoFormPairing_symm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4)
    (a b : deRhamCohomology (IM := I) (M := M) 2) :
    deRhamTwoFormPairing g o a b = deRhamTwoFormPairing g o b a := by
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 a
  obtain ⟨β, rfl⟩ := closedFormToDeRham_surjective 2 b
  simp only [deRhamTwoFormPairing, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply,
    LinearMap.liftQ₂_mk]
  exact closedTwoFormPairing_symm g o α β

end IndexTheory
