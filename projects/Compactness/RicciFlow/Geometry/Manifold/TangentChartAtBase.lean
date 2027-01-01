/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The tangent bundle at the base point of its chart

- `RicciFlow.Geometry.symmL_trivializationAt_self_apply`: the trivialization of the tangent
  bundle at `p`, read at `p`, is the identity.
- `RicciFlow.Geometry.hasFDerivAt_extChartAt_comp_of_mfderiv_eq_id`: if `Φ : E → M` is
  differentiable at `0` with `dΦ_0 = id`, then the chart expression `φ_{Φ 0} ∘ Φ` has Fréchet
  derivative `id` at `0`.

Moved without change of name or statement from `RicciFlow.Bamler.Spacetime.MyersSteenrodLocal`,
which imports this module.
-/

open Bundle Filter Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace RicciFlow.Geometry

section TangentChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The trivialization of the tangent bundle at `p`, read at `p`, is the identity. -/
theorem symmL_trivializationAt_self_apply (p : M) (v : E) :
    (trivializationAt E (TangentSpace I) p).symmL ℝ p v = v := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H p)]
  exact (tangentBundleCore I M).coordChange_self (achart H p) p (mem_chart_source H p) v

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- If `Φ : E → M` is differentiable at `0` with `dΦ_0 = id`, then the chart expression
`φ_p ∘ Φ` (with `p = Φ 0`) has Fréchet derivative `id` at `0`. -/
theorem hasFDerivAt_extChartAt_comp_of_mfderiv_eq_id {Φ : E → M}
    (hΦ : MDifferentiableAt 𝓘(ℝ, E) I Φ 0)
    (hdΦ : mfderiv 𝓘(ℝ, E) I Φ 0 = ContinuousLinearMap.id ℝ E) :
    HasFDerivAt (extChartAt I (Φ 0) ∘ Φ) (ContinuousLinearMap.id ℝ E) 0 := by
  have h := hΦ.hasMFDerivAt
  rw [hdΦ] at h
  have h2 := h.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ,
    CompTriple.comp_eq, id_eq] at h2
  convert h2 using 1
  ext v
  rfl

end TangentChart

end RicciFlow.Geometry
