/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.ExtendedOpenParabolic
/-! # Monotonicity of extended relative unscathedness -/
set_option autoImplicit false
namespace RicciFlow.Geometry.RicciFlowSpacetime
universe u
variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
  {𝓢 : RicciFlowSpacetime I 𝓜}

/-- Smaller radii and future heights preserve relative extended unscathedness. -/
theorem IsExtendedOpenUnscathed.mono {x : 𝓜} {L L' : ENNReal} {Tp Tp' : ℝ}
    (h : 𝓢.IsExtendedOpenUnscathed x L Tp) (hL : L' ≤ L) (hp : Tp' ≤ Tp) :
    𝓢.IsExtendedOpenUnscathed x L' Tp' := by
  refine ⟨fun r hr hrL => h.1 r hr (hrL.trans_le hL), ?_⟩
  intro y htime hd t ht hage hfuture
  exact h.2 y htime (hd.trans_le hL) t ht
    (hage.trans_le (pow_le_pow_left' hL 2))
    (hfuture.trans_le (add_le_add le_rfl hp))

end RicciFlow.Geometry.RicciFlowSpacetime
