/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two regular structures.
-/
import AnalyticGerms

/-! # Full rank in an arbitrary incident projective patch

Use only scalar restrictions of holomorphic germs. A different ambient
representative may be chosen for each linear functional on the chart.
-/

noncomputable section
open Filter Manifold
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {Y Z F : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ∞ Z] {β : Type*} [Fintype β] [DecidableEq β]

local notation "IC" => 𝓘(ℂ, F)

/-- If R agrees with the full tuple of ratios near the chart center,
its derivative there is injective. The denominator coordinate is one. -/
theorem ratio_rank {w : Y → β → ℂ} {p : Z → Y} (hw : RatioPatches w)
    (hp : Continuous p) (hg : AnalyticGerms F w p) (z : Z) (b : β)
    (hb : w (p z) b ≠ 0) (R : F → β → ℂ) :
    let c := chartAt F z
    (∀ᶠ t in 𝓝 (c z), ∀ j, R t j = (w (p (c.symm t)) b)⁻¹ * w (p (c.symm t)) j) →
    ContDiffAt ℂ ∞ R (c z) ∧ Function.Injective (fderiv ℂ R (c z)) := by
  intro c he
  have hz := mem_chart_source F z
  have ht := c.map_source hz
  have hc : ContMDiffAt IC IC ∞ c.symm (c z) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z) ht
  let P := fun j y => (w y b)⁻¹ * w y j
  have hP (j : β) : ProjectiveGerm w (p z) (P j) := by
    by_cases h : j = b
    · subst j
      refine ⟨b, hb, fun _ => 1, contDiffAt_const, ?_⟩
      filter_upwards [(hw b).1.eventually_mem hb] with y hy
      exact inv_mul_cancel₀ hy
    exact ⟨b, hb, fun u => u ⟨j, h⟩, contDiffAt_apply ℂ ℂ _ _, Eventually.of_forall fun _ => rfl⟩
  have hR : ContDiffAt ℂ ∞ R (c z) := by
    apply contDiffAt_pi.mpr
    intro j
    have h : ContMDiffAt IC 𝓘(ℂ) ∞ (P j ∘ p) (c.symm (c z)) := by
      rw [c.left_inv hz]
      exact (hg z _).mpr ⟨P j, hP j, EventuallyEq.rfl⟩
    refine (h.comp (c z) hc).contDiffAt.congr_of_eventuallyEq ?_
    exact he.mono fun _ ht' => ht' j
  refine ⟨hR, rank_of_linear_germs (hR.differentiableAt (by simp)) ?_⟩
  intro L
  obtain ⟨g, hg', he'⟩ := linear_chart_germ hg z L
  obtain ⟨H, hH, hrep⟩ := projective_germ_in_patch hw hb hg'
  let D := fun t : β → ℂ => fun j : {k // k ≠ b} => t j.val
  have hD : ContDiff ℂ ∞ D := contDiff_pi.mpr fun j => contDiff_apply ℂ ℂ _
  have h₀ : D (R (c z)) = affineRatios b (w (p z)) := by
    funext j
    change R (c z) j.val = _
    rw [he.self_of_nhds, c.left_inv hz]
    rfl
  have h₂ : ContDiffAt ℂ ∞ H (D (R (c z))) := by rw [h₀]; exact hH.of_le le_top
  refine ⟨H ∘ D, (h₂.comp _ hD.contDiffAt).differentiableAt (by simp), ?_⟩
  have h₃ : Tendsto (p ∘ c.symm) (𝓝 (c z)) (𝓝 (p z)) := by
    have h := hp.continuousAt.comp hc.continuousAt
    simpa only [ContinuousAt, Function.comp_apply, c.left_inv hz] using h
  filter_upwards [he, he', h₃.eventually hrep] with t hr ht' h
  have eq : D (R t) = affineRatios b (w ((p ∘ c.symm) t)) := funext fun j => hr j.val
  exact (congrArg H eq).trans (h.symm.trans ht')

end MMPCheck.Projective
end
