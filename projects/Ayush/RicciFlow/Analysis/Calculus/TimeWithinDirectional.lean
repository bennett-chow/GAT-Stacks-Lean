/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation

/-! # Actual spatial/time derivative commutation on a closed slab -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed spatial derivative has its actual within-time derivative, commuting
with differentiation of the actual within-time derivative. The original time
set is retained, including its endpoints. -/
theorem hasDerivWithinAt_spatial_directional
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) (hU : IsOpen U)
    {u : ℝ → E → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ U))
    {t : ℝ} {x : E} (ht : t ∈ J) (hx : x ∈ U) (v : E) :
    HasDerivWithinAt (fun s => fderiv ℝ (u s) x v)
      (fderiv ℝ (fun y => derivWithin (fun s => u s y) J t) x v) J t := by
  have hc := DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn hJ hU hu
  have hs : ContDiffOn ℝ ∞ (fun s => fderiv ℝ (u s) x) J :=
    hc.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs => ⟨hs, hx⟩)
  have hd := ((hs.differentiableOn (by simp) t ht).hasDerivWithinAt).clm_apply
    (hasDerivWithinAt_const t J v)
  have heq := DifferentialGeometry.Analysis.fderiv_derivWithin_time_comm hJ hacc hU ht hx hu
  simpa only [heq, zero_smul, map_zero, zero_add, add_zero] using hd

end RicciFlow.Analysis.Calculus
