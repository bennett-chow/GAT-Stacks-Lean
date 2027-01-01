/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.FDeriv.Even
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Actual gradients of even functions on a vector space -/

open Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Local evenness forces the actual metric gradient at the origin to vanish.
No metric symmetry or potential smoothness is needed for this totalized API. -/
theorem gradFun_zero_of_eventually_even
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) {f : E → ℝ}
    (heven : ∀ᶠ x in 𝓝 (0 : E), f (-x) = f x) : gradFun g f 0 = 0 := by
  apply gradFun_eq_zero_of_mfderiv_eq_zero
  rw [mfderiv_eq_fderiv]
  exact fderiv_zero_of_eventually_even heven

end DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Invariance of a potential under the full standard orthogonal group produces
its zero actual metric gradient at the common fixed point. -/
theorem gradFun_zero_of_orthogonal_invariant
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) {f : E → ℝ}
    (hf : ∀ A : E ≃ₗᵢ[ℝ] E, ∀ x : E, f (A x) = f x) : gradFun g f 0 = 0 := by
  apply gradFun_zero_of_eventually_even
  exact Filter.Eventually.of_forall (hf (LinearIsometryEquiv.neg ℝ))

end DifferentialGeometry.Geometry.Operator
