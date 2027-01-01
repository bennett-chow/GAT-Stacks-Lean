import Continuation.SignatureTensorL2.MixedSections

/-! Original inverse identities between zero-upper-degree mixed and covariant sections. -/
noncomputable section
namespace DifferentialGeometry


open Bundle Set ContinuousLinearMap

open scoped Manifold Topology Bundle ContDiff BigOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
variable {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
variable {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

namespace MixedSection
variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
variable (n : WithTop ℕ∞) [ContMDiffVectorBundle n F E IB]
omit [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace B]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem zero_fiber_eq_smul_constOfIsEmpty {x : B}
    (ψ : Bundle.continuousMultilinearMap 𝕜 0 F E x) :
    (ψ Fin.elim0) • (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 => E x) 1
      : Bundle.continuousMultilinearMap 𝕜 0 F E x) = ψ := by
  apply Bundle.continuousMultilinearMap.ext
  intro m
  rw [smul_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, smul_eq_mul, mul_one]
  exact (congrArg ψ (Subsingleton.elim _ _)).symm

@[simp]
theorem toMultilinearSection_fromMultilinearSection {s : ℕ}
    (α : MultilinearSection 𝕜 F IB E n s) :
    (fromMultilinearSection n α).toMultilinearSection n = α := by
  apply ContMDiffSection.ext
  intro x
  change ((eval₀ (F := F) (E := E) x).smulRight (α x))
      (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 => E x) 1) = α x
  rw [ContinuousLinearMap.smulRight_apply, eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]

@[simp]
theorem fromMultilinearSection_toMultilinearSection {s : ℕ}
    (T : MixedSection 𝕜 F IB E n 0 s) :
    fromMultilinearSection n (T.toMultilinearSection n) = T := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro ψ
  change ((eval₀ (F := F) (E := E) x).smulRight (T x
      (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 => E x) 1))) ψ = T x ψ
  rw [ContinuousLinearMap.smulRight_apply, eval₀_apply]
  rw [← map_smul (T x), zero_fiber_eq_smul_constOfIsEmpty ψ]
end MixedSection
end DifferentialGeometry
