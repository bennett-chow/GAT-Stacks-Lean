/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.DSlope

/-! # Smooth divided differences at the diagonal

The canonical `dslope` agrees with the integral Hadamard factor for smooth
functions with complete codomain. Completeness is needed for the integral
factorization, even though smoothness of a totalized integral alone can be
stated without it.
-/

open scoped ContDiff
open DifferentialGeometry.Analysis.Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- For a smooth function, the canonical divided difference is its actual
integral Hadamard factor, including the value on the diagonal. -/
theorem dslope_eq_hadamardFactor {f : ℝ → F} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    dslope f a = hadamardFactor f a := by
  funext x
  by_cases hx : x = a
  · subst x
    simp [dslope_same, hadamardFactor]
  · apply (smul_right_injective F (sub_ne_zero.mpr hx))
    change (x - a) • dslope f a x = (x - a) • hadamardFactor f a x
    rw [sub_smul_dslope, ← hadamard_factorization f hf a x]

/-- A smooth function has a smooth canonical divided difference across its
base point. The value there is `deriv f a`, rather than a totalized quotient. -/
theorem ContDiff.dslope {f : ℝ → F} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (dslope f a) := by
  rw [dslope_eq_hadamardFactor hf a]
  exact hadamardFactor_contDiff f hf a
