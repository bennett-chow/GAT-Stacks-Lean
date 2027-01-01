/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.SurvivalComposition
import RicciFlow.Bamler.Spacetime.ExtendedOpenParabolic
/-! # Interior past endpoints exclude a fixed unscathed radius

Only admitted ambient times are used. No conclusion is imposed at the ambient
past boundary, where a flat flow may have infinite curvature radius.
-/
set_option autoImplicit false
open Set
open scoped ENNReal
namespace RicciFlow.Geometry.RicciFlowSpacetime
universe u
variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
  {𝓢 : RicciFlowSpacetime I 𝓜}

/-- A fixed positive unscathed radius cannot persist near an interior past bound. -/
theorem exists_pos_not_extendedOpenUnscathed_near_lowerBound
    (x : 𝓜) {a r : ℝ} (ha : ∀ t ∈ 𝓢.survivalTimes x, a ≤ t)
    (hr : 0 < r) (hpast : ∃ s ∈ I, s < a) :
    ∃ ε > 0, ∀ t ∈ 𝓢.survivalTimes x, t < a + ε →
      ¬𝓢.IsExtendedOpenUnscathed (𝓢.survivalPoint x t) (ENNReal.ofReal r) 0 := by
  obtain ⟨s₀, hs₀, hs₀a⟩ := hpast
  let ε := min ((a - s₀) / 2) (r ^ 2 / 4)
  have hε : 0 < ε := lt_min (half_pos (sub_pos.mpr hs₀a))
    (div_pos (sq_pos_of_pos hr) (by norm_num))
  have hεa : ε ≤ (a - s₀) / 2 := min_le_left _ _
  have hεr : ε ≤ r ^ 2 / 4 := min_le_right _ _
  refine ⟨ε, hε, ?_⟩
  intro t ht hta hu
  have hat := ha t ht
  have hlow : a - ε ∈ I := 𝓢.ordConnected.out hs₀
    (𝓢.survivalTimes_subset x ht) ⟨by linarith, by linarith⟩
  have htime := 𝓢.time_survivalPoint ht
  have hdist : 𝓢.sliceEDist (𝓢.time (𝓢.survivalPoint x t))
      (𝓢.survivalPoint x t) (𝓢.survivalPoint x t) < ENNReal.ofReal r := by
    rw [𝓢.sliceEDist_self rfl]
    exact ENNReal.ofReal_pos.mpr hr
  have hage : ENNReal.ofReal (𝓢.time (𝓢.survivalPoint x t) - (a - ε)) <
      ENNReal.ofReal r ^ (2 : ℕ) := by
    rw [htime, ← ENNReal.ofReal_pow hr.le]
    apply (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hr)).mpr
    linarith [sq_pos_of_pos hr]
  have hsurv := hu.2 (𝓢.survivalPoint x t) rfl hdist (a - ε) hlow hage
    (by rw [htime]; linarith)
  have hfull := (survivesTo_survivalPoint ht).trans (survivesTo_survivalPoint hsurv)
  have := ha (a - ε) hfull.mem_survivalTimes
  linarith

end RicciFlow.Geometry.RicciFlowSpacetime
