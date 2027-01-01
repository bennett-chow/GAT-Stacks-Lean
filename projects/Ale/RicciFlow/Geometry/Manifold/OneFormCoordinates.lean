/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # Actual coefficients of a vector-valued one-form in a source chart -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set
open scoped Manifold
namespace Manifold
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual pullback of a vector-valued one-form through an inverse chart. -/
def oneFormInExtChart (omega : ∀ x : N, TangentSpace J x →L[ℝ] E) (p : N) (z : P) :
    P →L[ℝ] E :=
  (omega ((extChartAt J p).symm z)).comp
    (mfderiv 𝓘(ℝ, P) J (extChartAt J p).symm z)

/-- Composing chart coefficients with the actual chart derivative recovers the
original one-form, by the actual inverse-chart derivative identity. -/
theorem oneFormInExtChart_comp_mfderiv [J.Boundaryless] [IsManifold J 1 N]
    (omega : ∀ x : N, TangentSpace J x →L[ℝ] E) (p : N) {x : N}
    (hx : x ∈ (extChartAt J p).source) :
    (oneFormInExtChart omega p (extChartAt J p x)).comp
      (mfderiv J 𝓘(ℝ, P) (extChartAt J p) x) = omega x := by
  have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := J) hx
  rw [J.range_eq_univ, mfderivWithin_univ] at hi
  unfold oneFormInExtChart
  rw [ContinuousLinearMap.comp_assoc, hi, ContinuousLinearMap.comp_id,
    (extChartAt J p).left_inv hx]

end Manifold
