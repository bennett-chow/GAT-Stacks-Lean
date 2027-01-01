/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-! # The quadratic cone and its singular vertex -/

public section

namespace Smoothability.Kummer

/-- The quadratic cone, with its subspace topology in complex three-space. -/
abbrev QuadricCone := {z : ℂ × ℂ × ℂ // z.1 * z.2.2 = z.2.1 ^ 2}

/-- The singular vertex of the quadratic cone. -/
@[expose] def coneVertex : QuadricCone := ⟨0, by simp⟩

end Smoothability.Kummer
