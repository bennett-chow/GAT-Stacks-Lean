/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two presentations of the regular locus.
-/
import AnalyticGerms
import ChartOpen

/-! # The point identification is open

The chart at the supplied point has enough scalar germs to distinguish
all its tangent directions. Their ambient extensions are holomorphic
in the constructed charts, so the chart derivative has no kernel.
-/

noncomputable section
open Filter Manifold
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {Y F Z V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace V]
    [ChartedSpace F Z] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ Z] [IsManifold 𝓘(ℂ, F) ∞ V]
    {β : Type*} [Fintype β] [DecidableEq β]

local notation "IC" => 𝓘(ℂ, F)

/-- The target only needs holomorphicity of the restricted ambient
germs. No continuity of an inverse label map is presumed. -/
theorem germ_open {w : Y → β → ℂ} {q : V → Y}
    (a : Z → V) (h : ContMDiff IC IC ∞ a) (hg : AnalyticGerms F w (q ∘ a))
    (ht : ∀ v g, ProjectiveGerm w (q v) g → ContMDiffAt IC 𝓘(ℂ) ∞ (g ∘ q) v) :
    IsOpenMap a := by
  apply chart_open a h
  intro z
  let c := chartAt F z
  let d := chartAt F (a z)
  have hc : z ∈ c.source := mem_chart_source _ _
  have hd : a z ∈ d.source := mem_chart_source _ _
  have hc' : c ∈ IsManifold.maximalAtlas IC ∞ Z := IsManifold.chart_mem_maximalAtlas z
  have hd' : d ∈ IsManifold.maximalAtlas IC ∞ V := IsManifold.chart_mem_maximalAtlas (a z)
  let A := a ∘ c.symm
  have ha : ContMDiffAt IC IC ∞ A (c z) :=
    (h _).comp _ (contMDiffAt_symm_of_mem_maximalAtlas hc' (c.map_source hc))
  have he : A (c z) = a z := congrArg a (c.left_inv hc)
  have hda : ContMDiffAt IC IC ∞ d (A (c z)) := by
    rw [he]
    exact contMDiffAt_of_mem_maximalAtlas hd' hd
  have hR := (hda.comp (c z) ha).contDiffAt
  refine rank_of_linear_germs (hR.differentiableAt (by simp)) ?_
  intro L
  obtain ⟨g, hg', hl⟩ := linear_chart_germ hg z L
  have hG : ContMDiffAt IC 𝓘(ℂ) ∞ ((g ∘ q) ∘ d.symm) (d (A (c z))) := by
    rw [he]
    have h' : ContMDiffAt IC 𝓘(ℂ) ∞ (g ∘ q) (d.symm (d (a z))) := by
      rw [d.left_inv hd]
      exact ht (a z) g hg'
    exact h'.comp _ (contMDiffAt_symm_of_mem_maximalAtlas hd' (d.map_source hd))
  refine ⟨(g ∘ q) ∘ d.symm, hG.contDiffAt.differentiableAt (by simp), ?_⟩
  have hm : A (c z) ∈ d.source := he.symm ▸ hd
  filter_upwards [hl, ha.continuousAt.eventually (d.open_source.eventually_mem hm)] with x hx hy
  exact (congrArg (g ∘ q) (d.left_inv hy)).trans hx

end MMPCheck.Projective
end
