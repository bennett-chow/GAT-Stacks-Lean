/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitImmersedThickeningOrientation

/-! # Audit 001: the immersed-thickening orientation child

Axiom closure of `immersedThickeningOrientation` and of the cone-link orientation it closes,
at the universe levels used by `coneLinkOrientation_of_thickening`.
-/

set_option autoImplicit false
open RicciFlow.Bamler.Structure

#print axioms immersedThickeningOrientation

/-- The consumer instance: `ConeLinkOrientationStatement` from the proved child. -/
theorem coneLinkOrientation_audit001 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k m : ℕ} : ConeLinkOrientationStatement.{0} E k m :=
  coneLinkOrientation_of_thickening immersedThickeningOrientation.{0, 0, 0, 0}

#print axioms coneLinkOrientation_audit001
