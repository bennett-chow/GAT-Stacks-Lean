/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Lie.Abelian
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Lie algebras of dimension at most one

The low-dimensional integration branch is abelian before any group or quotient
is constructed. No small-quotient argument is needed for this conclusion.
-/

namespace LieAlgebra
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]

/-- A Lie algebra of dimension at most one has identically zero bracket. -/
theorem isLieAbelian_of_finrank_le_one (hdim : Module.finrank K L ≤ 1) : IsLieAbelian L := by
  obtain ⟨b, hb⟩ := finrank_le_one_iff.mp hdim
  constructor
  intro v w
  obtain ⟨a, rfl⟩ := hb v
  obtain ⟨c, rfl⟩ := hb w
  simp only [lie_smul, smul_lie, lie_self, smul_zero]

end LieAlgebra
