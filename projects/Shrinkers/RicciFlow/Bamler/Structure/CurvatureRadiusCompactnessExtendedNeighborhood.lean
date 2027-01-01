/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.ExtendedOpenParabolic

/-! # Restricting actual extended-radius neighborhoods

The ordinary extended neighborhood and its unscathedness are monotone in the
radius and future budget. Combined with the existing finite-radius identities,
these give the finite ordinary neighborhoods needed in III `Lem_tdrrm_h` from
the actual extended-radius output of clause (g), including infinite radius.
-/

set_option autoImplicit false
open Set
open scoped ENNReal
namespace RicciFlow.Geometry.RicciFlowSpacetime
universe u
variable {I : Set ℝ} {M : Type u} [TopologicalSpace M] (S : RicciFlowSpacetime I M)

/-- Increasing the extended radius and future budget enlarges the actual
ordinary neighborhood, with the same slice distances and worldlines. -/
theorem extendedOpenParabolicNbhd_mono
    {x : M} {L L' : ℝ≥0∞} {Tp Tp' : ℝ}
    (hL : L' ≤ L) (hp : Tp' ≤ Tp) :
    S.extendedOpenParabolicNbhd x L' Tp' ⊆ S.extendedOpenParabolicNbhd x L Tp := by
  rintro z ⟨y, ht, hd, hyz, hm, hzp⟩
  exact ⟨y, ht, hd.trans_le hL, hyz, hm.trans_le (pow_le_pow_left' hL 2),
    hzp.trans_le (add_le_add le_rfl hp)⟩

variable {S}

/-- Unscathedness restricts to smaller extended radii and future budgets,
retaining compactness in the original slice topology. -/
theorem IsExtendedOpenUnscathed.mono
    {x : M} {L L' : ℝ≥0∞} {Tp Tp' : ℝ}
    (h : S.IsExtendedOpenUnscathed x L Tp) (hL : L' ≤ L) (hp : Tp' ≤ Tp) :
    S.IsExtendedOpenUnscathed x L' Tp' := by
  refine ⟨fun r hr hrL => h.1 r hr (hrL.trans_le hL), ?_⟩
  intro y ht hd t hti hm htp
  exact h.2 y ht (hd.trans_le hL) t hti (hm.trans_le (pow_le_pow_left' hL 2))
    (htp.trans_le (add_le_add le_rfl hp))

end RicciFlow.Geometry.RicciFlowSpacetime
