/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted extension of scalar holomorphic germs from an immersion.
-/
import GermSeries
import HolomorphicLeftInverse

/-! # Extend a scalar holomorphic germ in an incident projective patch -/

noncomputable section
open Filter Manifold
open scoped Manifold ContDiff Topology
open private insertDen insert_at insert_smooth from AmbientAtlasGerms

namespace MMPCheck.Projective

variable {Y Z F : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ∞ Z]
    {β : Type*} [Fintype β] [DecidableEq β]

local notation "IC" => 𝓘(ℂ, F)

/-- Extend by composing the scalar function in the chart with a local
left inverse and inserting the missing denominator coordinate. The
representative on the whole target is used only as a germ. -/
theorem scalar_extension {w : Y → β → ℂ} {p : Z → Y} (hw : RatioPatches w)
    (hp : Continuous p) (z : Z) (b : β) (hb : w (p z) b ≠ 0) (R : F → β → ℂ) :
    let c := chartAt F z
    ContDiffAt ℂ ∞ R (c z) → Function.Injective (fderiv ℂ R (c z)) →
    (∀ᶠ t in 𝓝 (c z), ∀ j, R t j = (w (p (c.symm t)) b)⁻¹ * w (p (c.symm t)) j) →
    ∀ φ : Z → ℂ, ContMDiffAt IC 𝓘(ℂ) ∞ φ z →
      ∃ g : Y → ℂ, ProjectiveGerm w (p z) g ∧ φ =ᶠ[𝓝 z] g ∘ p := by
  intro c hR hr he φ hφ
  have hz : z ∈ c.source := mem_chart_source F z
  have hc : ContMDiffAt IC IC ∞ c.symm (c z) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z) (c.map_source hz)
  have hd : ContDiffAt ℂ ∞ (φ ∘ c.symm) (c z) := by
    have h : ContMDiffAt IC 𝓘(ℂ) ∞ φ (c.symm (c z)) := by rwa [c.left_inv hz]
    exact (h.comp _ hc).contDiffAt
  obtain ⟨H, hH, hi⟩ := holomorphic_left_inverse R (c z) hR hr
  let A := (φ ∘ c.symm) ∘ H
  have hA : ContDiffAt ℂ ∞ A (R (c z)) := by
    apply ContDiffAt.comp _ _ hH
    rw [show H (R (c z)) = c z from hi.self_of_nhds]
    exact hd
  let B := A ∘ insertDen b
  have hB : ContDiffAt ℂ ω B (affineRatios b (w (p z))) := by
    have hI : ContDiff ℂ ω (insertDen b) := contDiff_pi.mpr (insert_smooth b)
    apply analytic_germ_of_complex_smooth
    apply ContDiffAt.comp _ _ (hI.of_le (show ∞ ≤ (ω : WithTop ℕ∞) from le_top)).contDiffAt
    have h₀ : insertDen b (affineRatios b (w (p z))) = R (c z) := by
      funext j
      rw [insert_at hb, he.self_of_nhds, c.left_inv hz]
    rw [h₀]
    exact hA
  refine ⟨fun y => B (affineRatios b (w y)), ⟨b, hb, B, hB, Eventually.of_forall fun _ => rfl⟩, ?_⟩
  have ht := c.continuousAt hz
  filter_upwards [c.open_source.eventually_mem hz, ht.eventually he, ht.eventually hi,
    hp.continuousAt.eventually ((hw b).1.eventually_mem hb)] with y hy hye hyi hyb
  have h₀ : insertDen b (affineRatios b (w (p y))) = R (c y) := by
    funext j
    rw [insert_at (show w (p y) b ≠ 0 from hyb), hye, c.left_inv hy]
  change φ y = φ (c.symm (H (insertDen b (affineRatios b (w (p y))))))
  rw [h₀, show H (R (c y)) = c y from hyi, c.left_inv hy]

end MMPCheck.Projective
end
