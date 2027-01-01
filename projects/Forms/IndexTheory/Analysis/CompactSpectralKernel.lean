import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Detecting the kernel of a compact self-adjoint operator by nonzero eigenspaces -/
noncomputable section
open Module.End
open scoped InnerProductSpace

namespace ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A vector lies in the kernel of a compact self-adjoint operator exactly when it is
orthogonal to every eigenspace with nonzero eigenvalue. No injectivity is required. -/
theorem apply_eq_zero_iff_orthogonal_nonzero_eigenspaces (T : H →L[ℝ] H)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) (u : H) :
    T u = 0 ↔ ∀ m : ℝ, m ≠ 0 → ∀ v ∈ eigenspace T.toLinearMap m, ⟪u, v⟫_ℝ = 0 := by
  constructor
  · intro hu m hm v hv
    have he : T v = m • v := (mem_eigenspace_iff).mp hv
    have h : ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := hs u v
    rw [hu, he, inner_zero_left, inner_smul_right] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hm
  · intro hu
    have hz : T u ∈ (⨆ m : ℝ, eigenspace T.toLinearMap m)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro m
      apply (Submodule.mem_orthogonal' _ _).mpr
      intro v hv
      have he : T v = m • v := mem_eigenspace_iff.mp hv
      have hsym : ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := hs u v
      rw [hsym, he, inner_smul_right]
      by_cases hm : m = 0
      · simp only [hm, zero_mul]
      · rw [hu m hm v hv, mul_zero]
    rw [orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hz
    exact hz

end ContinuousLinearMap
