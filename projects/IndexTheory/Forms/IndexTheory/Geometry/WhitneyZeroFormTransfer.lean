import IndexTheory.Geometry.WhitneyFormEmbedding

/-! # Scalar operators on Whitney zero-form fibres -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Whitney.Data
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Whitney transfer acts trivially on scalar multiplication of zero-forms. -/
theorem transfer_zero_smul_id (W : Whitney.Data E M) (k : M → M → ℝ) (x y : M) :
    W.transfer 0 (fun x y => k x y • ContinuousLinearMap.id ℝ (E [⋀^Fin 0]→L[ℝ] ℝ)) x y =
      k x y • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ) := by
  ext β v
  simp only [Whitney.Data.transfer, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul,
    Whitney.Data.ι, Whitney.Data.ρ, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  exact congrArg (fun w : Fin 0 → EuclideanSpace ℝ (Fin W.n) => k x y * β w)
    (Subsingleton.elim _ _)
end IndexTheory.Whitney.Data
