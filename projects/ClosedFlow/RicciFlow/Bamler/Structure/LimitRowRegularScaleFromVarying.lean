/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleGeneral
import RicciFlow.Bamler.Structure.LimitRowRegularScalePrecompactVarying

/-! # The fixed-age regular-scale statements as corollaries of the varying-age ones

The frozen statements of `LimitRowRegularScaleGeneral.lean` are the constant-age cases
`s k = a` of the primed statements of `LimitRowRegularScaleStatements.lean`: the floors
`RegularScaleFloor` and `RegularScaleFloor'`, the convergences `LimitRowPointsConvergeWithin`
and `LimitRowAlongPointsConverge`, and the inclusions `sliceManifoldInclusion` and
`sliceManifoldInclusion'` have the same bodies, and the fixed-age set of limits is contained in
the varying-age one.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bamler
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Fixed-age subconvergence from varying-age subconvergence.** -/
theorem limitRowRegularScaleSubconverge_of_varying
    (h : LimitRowRegularScaleSubconvergeStatement'.{u} E) :
    LimitRowRegularScaleSubconvergeStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ κ hκ x hx
  exact h Y Z hlim φ R C hZ a ha ρ hρ κ hκ (fun _ => a) tendsto_const_nhds x hx

/-- **Fixed-age limits lie in `ℛ_{-a}`** (the constant-age case of
`limitRowRegularScaleLimitSlice'`). -/
theorem limitRowRegularScaleLimitSlice_of_varying :
    LimitRowRegularScaleLimitSliceStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ κ hκ x hx p hp
  exact limitRowRegularScaleLimitSlice' Y Z hlim φ R C hZ a ha ρ hρ κ hκ (fun _ => a)
    tendsto_const_nhds x hx p hp

/-- The fixed-age limits are among the varying-age limits. -/
theorem limitRowRegularScaleLimits_subset_varying [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (a ρ : ℝ) (n : ℕ) :
    limitRowRegularScaleLimits Z φ R C a ρ n ⊆ limitRowRegularScaleLimits' Z φ R C a ρ n :=
  fun _ ⟨κ, hκ, x, hx, hc⟩ => ⟨κ, hκ, fun _ => a, tendsto_const_nhds, x, hx, hc⟩

/-- **Fixed-age precompactness from varying-age precompactness.** -/
theorem limitRowRegularScaleLimitPrecompact_of_varying
    (h : LimitRowRegularScaleLimitPrecompactStatement'.{u} E) :
    LimitRowRegularScaleLimitPrecompactStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ
  exact (h Y Z hlim φ R C hZ a ha ρ hρ).of_isClosed_subset isClosed_closure
    (closure_mono (limitRowRegularScaleLimits_subset_varying Z φ R C a ρ _))

/-- **Fixed-age compact capture from varying-age compact capture.** -/
theorem limitRowRegularScaleLimitCompact_of_varying
    (h : LimitRowRegularScaleLimitCompactStatement'.{u} E) :
    LimitRowRegularScaleLimitCompactStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ
  obtain ⟨K, hK, hcap⟩ := h Y Z hlim φ R C hZ a ha ρ hρ
  exact ⟨K, hK, fun κ hκ x hx p hp =>
    hcap κ hκ (fun _ => a) tendsto_const_nhds x hx p hp⟩

/-- **The frozen precompactness statement over the varying-age subconvergence statement and the
diagonal child.** -/
theorem limitRowRegularScaleLimitPrecompact_of_children'
    (hsub : LimitRowRegularScaleSubconvergeStatement'.{u} E)
    (hdiag : LimitRowRegularScaleDiagonalStatement'.{u} E) :
    LimitRowRegularScaleLimitPrecompactStatement.{u} E :=
  limitRowRegularScaleLimitPrecompact_of_varying
    (limitRowRegularScaleLimitPrecompact'_of_children hsub hdiag)

end RicciFlow.Bamler.Structure
