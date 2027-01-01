/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Order.Compact

/-! # Uniform separation from zero for compactly indexed continuous families -/
open Set Filter Topology

namespace IsCompact
variable {P E F : Type*} [TopologicalSpace P] [TopologicalSpace E]
  [NormedAddCommGroup F]

/-- A continuous family that is nonzero on a compact set at one parameter has
one positive norm lower bound there for all nearby parameters. No separation,
countability or local compactness of the parameter or spatial space is needed;
the compact set may be empty. -/
theorem exists_uniform_norm_lower_bound {K Ω : Set E} (hK : IsCompact K)
    (G : P → E → F) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {p₀ : P}
    (hG : ContinuousOn (Function.uncurry G) (univ ×ˢ Ω))
    (hne : ∀ x ∈ K, G p₀ x ≠ 0) :
    ∃ δ > 0, ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧
      ∀ p ∈ U, ∀ x ∈ K, δ ≤ ‖G p x‖ := by
  have hc : ContinuousOn (fun x => ‖G p₀ x‖) K :=
    (hG.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨mem_univ p₀, hKΩ hx⟩)).norm
  obtain ⟨ε, hε, hbound⟩ := hK.exists_forall_le' hc
    (a := (0 : ℝ)) (fun x hx => norm_pos_iff.mpr (hne x hx))
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, ε / 2 < ‖G p x‖ := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hcAt : ContinuousAt (fun q : P × E => ‖G q.1 q.2‖) (p₀, x) :=
      ((hG (p₀, x) ⟨mem_univ _, hKΩ hx⟩).continuousAt
        ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _, hKΩ hx⟩)).norm
    exact continuousAt_const.eventually_lt hcAt (lt_of_lt_of_le (half_lt_self hε) (hbound x hx))
  obtain ⟨U, hsub, hU, hp⟩ := mem_nhds_iff.mp hev
  exact ⟨ε / 2, half_pos hε, U, hU, hp, fun p hp x hx => (hsub hp x hx).le⟩

end IsCompact
