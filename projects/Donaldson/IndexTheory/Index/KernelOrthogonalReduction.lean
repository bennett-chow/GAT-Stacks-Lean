import IndexTheory.Index.CompactErrorEstimate
import Mathlib.Tactic.Linter
noncomputable section
open scoped NNReal
namespace IndexTheory.Index.KernelOrthogonalReduction
variable {E Z W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : E →L[ℝ] (Z×W))
/-- The actual Hilbert orthogonal removal of the operator kernel. -/
def reduced : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - D.ker.starProjection

theorem reduced_output (x : E) : D (reduced D x)=D x := by
  change D (x-D.ker.starProjection x)=D x
  rw [map_sub,show D (D.ker.starProjection x)=0 from D.ker.starProjection_apply_mem x,sub_zero]

theorem reduced_mem (x : E) : reduced D x ∈ D.kerᗮ :=
  D.ker.sub_starProjection_mem_orthogonal x

/-- A proved lower bound on the actual kernel complement controls every
kernel-reduced coefficient, with the same original output. -/
theorem exists_reduced_bound
    (h : ∃ K : ℝ≥0, AntilipschitzWith K (D.domRestrict D.kerᗮ)) :
    ∃ K : ℝ, 0≤K ∧ ∀ x, ‖reduced D x‖≤K*‖D x‖ := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K,K.coe_nonneg,?_⟩
  intro x
  let u : D.kerᗮ := ⟨reduced D x,reduced_mem D x⟩
  have hb := (D.domRestrict D.kerᗮ).bound_of_antilipschitz hK u
  change ‖reduced D x‖≤(K:ℝ)*‖D (reduced D x)‖ at hb
  rwa [reduced_output] at hb
end IndexTheory.Index.KernelOrthogonalReduction
#lint- only unusedArguments simpNF synTaut
