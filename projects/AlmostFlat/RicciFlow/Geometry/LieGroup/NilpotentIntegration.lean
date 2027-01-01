/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.SolvableIntegration
import RicciFlow.Geometry.LieGroup.NilpotentGroup

/-! # Actual simply connected nilpotent integration

Combining the constructed solvable integration with nilpotence of a connected
group whose canonical tangent algebra is nilpotent gives a genuine simply
connected nilpotent Lie group integrating every finite-dimensional real
nilpotent Lie algebra.
-/

noncomputable section
open scoped Manifold ContDiff
namespace LieAlgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing.IsNilpotent L]

/-- Every ordered integration of a nilpotent algebra is nilpotent as an actual
group. Connectedness is supplied by its genuine global coordinate diffeomorphism. -/
theorem OrderedIntegration.isNilpotent_group (s : OrderedIntegration L) :
    Group.IsNilpotent s.Group := by
  let : LieGroup s.model (minSmoothness ℝ 3) s.Group :=
    LieGroup.of_le (n := ∞) (by simp)
  let := s.isNilpotent_tangent
  exact LieGroup.isNilpotent_of_tangent_isNilpotent (I := s.model)

/-- Every finite-dimensional real nilpotent Lie algebra is the canonical tangent
algebra of an actual simply connected nilpotent Lie group. The returned integration
also contains an actual global ordered-exponential coordinate diffeomorphism. -/
theorem exists_nilpotent_orderedIntegration [FiniteDimensional ℝ L] :
    ∃ s : OrderedIntegration L, Group.IsNilpotent s.Group ∧ SimplyConnectedSpace s.Group := by
  obtain ⟨s⟩ := nonempty_orderedIntegration_of_nilpotent L
  exact ⟨s, s.isNilpotent_group, inferInstance⟩

end LieAlgebra
