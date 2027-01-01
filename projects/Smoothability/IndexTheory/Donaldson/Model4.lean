/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The model space for topological four-manifolds -/

@[expose] public section

namespace IndexTheory.Donaldson

/-- The standard real four-dimensional chart model. -/
abbrev Model4 := EuclideanSpace ℝ (Fin 4)

end IndexTheory.Donaldson
