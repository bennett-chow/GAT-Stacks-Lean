import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

namespace ContinuousAlternatingMap

/-- A top form vanishes on vectors killed by one nonzero linear functional. -/
theorem apply_eq_zero_of_common_kernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (A : E [⋀^Fin n]→L[ℝ] ℝ) (v : Fin n → E)
    (f : E →ₗ[ℝ] ℝ) (hf : f ≠ 0) (hv : ∀ i, f (v i) = 0) : A v = 0 := by
  have hdep : ¬ LinearIndependent ℝ v := by
    intro hi
    have ht := hi.span_eq_top_of_card_eq_finrank' (by simpa only [Fintype.card_fin] using hdim.symm)
    have hle : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hv i
    rw [ht] at hle
    exact hf (LinearMap.ker_eq_top.mp (top_unique hle))
  exact A.toAlternatingMap.map_linearDependent v hdep

end ContinuousAlternatingMap
