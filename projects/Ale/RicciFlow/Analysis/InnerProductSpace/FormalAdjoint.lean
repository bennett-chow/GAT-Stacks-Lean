/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Orthogonality and uniqueness for formal adjoints

Reused from `the IndexTheory library`, commit
`b99a8547d3bdc7cb9547c804a3732a4cef95dddb`, `IndexTheory/Hodge/FormalAdjoint.lean`.
The source statements and proofs are preserved and checked against this project's pins.

These lemmas concern linear maps between inner product spaces, without boundedness,
completeness, or finite-dimensionality assumptions. An integration-by-parts identity
can provide `LinearMap.IsAdjointPair` for differential operators on smooth forms.
Constructing that identity and proving existence of harmonic representatives are
separate geometric and analytic obligations.
-/

namespace LinearMap.IsAdjointPair

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {d : E →ₗ[𝕜] F} {δ : F →ₗ[𝕜] E}

/-- The kernel of a formal adjoint is the orthogonal complement of the original range.
No closed-range hypothesis is needed. -/
theorem orthogonal_range_eq_ker
    (h : LinearMap.IsAdjointPair (innerₛₗ 𝕜 (E := E)).flip
      (innerₛₗ 𝕜 (E := F)).flip d δ) :
    d.rangeᗮ = δ.ker := by
  ext y
  rw [Submodule.mem_orthogonal', LinearMap.mem_ker]
  constructor
  · intro hy
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    exact (h (δ y) y).symm.trans (hy (d (δ y)) ⟨δ y, rfl⟩)
  · intro hy z hz
    obtain ⟨x, rfl⟩ := hz
    simpa [hy] using h x y

/-- A vector that is both exact and killed by the formal adjoint is zero. -/
theorem eq_zero_of_mem_range_of_mem_ker
    (h : LinearMap.IsAdjointPair (innerₛₗ 𝕜 (E := E)).flip
      (innerₛₗ 𝕜 (E := F)).flip d δ)
    {y : F} (hy : y ∈ d.range) (hδ : y ∈ δ.ker) : y = 0 := by
  have horth : y ∈ d.rangeᗮ := h.orthogonal_range_eq_ker.symm ▸ hδ
  exact (inner_self_eq_zero (𝕜 := 𝕜)).mp
    (d.range.inner_right_of_mem_orthogonal hy horth)

/-- Two coclosed vectors differing by an exact vector are equal. This is the
uniqueness step for harmonic representatives once formal adjointness is proved. -/
theorem eq_of_sub_mem_range_of_mem_ker
    (h : LinearMap.IsAdjointPair (innerₛₗ 𝕜 (E := E)).flip
      (innerₛₗ 𝕜 (E := F)).flip d δ)
    {y z : F} (hy : y ∈ δ.ker) (hz : z ∈ δ.ker)
    (hyz : y - z ∈ d.range) : y = z := by
  exact sub_eq_zero.mp (h.eq_zero_of_mem_range_of_mem_ker hyz (δ.ker.sub_mem hy hz))

end LinearMap.IsAdjointPair
