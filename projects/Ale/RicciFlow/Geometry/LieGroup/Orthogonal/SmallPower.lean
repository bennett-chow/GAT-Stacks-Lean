/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Algebra.Group.UniformPower
import RicciFlow.Analysis.Matrix.OrthogonalCompact
import RicciFlow.Geometry.LieGroup.Orthogonal.Matrix

/-! # A dimension-uniform bounded power of an orthogonal matrix near identity

The positive exponent bound is chosen before the matrix, using compactness
and the pinned recurrence theorem. No explicit numerical bound is asserted.
-/

open scoped Matrix.Norms.L2Operator Topology
namespace Matrix

/-- Every real orthogonal matrix has a positive bounded power within a given
Frobenius distance of identity. The bound depends only on dimension and accuracy. -/
theorem exists_uniform_positive_pow_frobenius_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ A : orthogonalGroup (Fin n) ℝ,
      ∃ k : ℕ, 0 < k ∧ k ≤ N ∧
        frobeniusNorm (((A ^ k : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) -
          (1 : Matrix (Fin n) (Fin n) ℝ)) < ε := by
  let U : Set (orthogonalGroup (Fin n) ℝ) :=
    {A | frobeniusNorm ((A : Matrix (Fin n) (Fin n) ℝ) - 1) < ε}
  have hc : Continuous (fun A : orthogonalGroup (Fin n) ℝ =>
      frobeniusNorm ((A : Matrix (Fin n) (Fin n) ℝ) - 1)) := by
    simp_rw [← norm_frobeniusEuclideanEquiv]
    exact ((frobeniusEuclideanEquiv (n := Fin n)).continuous.comp
      (continuous_subtype_val.sub continuous_const)).norm
  have hU : U ∈ 𝓝 (1 : orthogonalGroup (Fin n) ℝ) :=
    (isOpen_lt hc continuous_const).mem_nhds (by
      change frobeniusNorm ((1 : Matrix (Fin n) (Fin n) ℝ) - 1) < ε
      rw [sub_self, ← norm_frobeniusEuclideanEquiv, map_zero, norm_zero]
      exact hε)
  exact TopologicalGroup.exists_uniform_positive_pow_mem hU

end Matrix
