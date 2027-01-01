/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Bundle.Section

/-! # Local metric extensions under scaling and time reparametrization -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Metric.Family

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Positive constant metric scaling and a smooth time map preserve the
actual local coefficient extensions. No openness or nondegeneracy is
required of either time set, and no compactness or boundary hypothesis
is used. -/
theorem LocallySmoothOn.scale_reparametrize
    {g : ℝ → SmoothRiemannianMetric I M} {J J' : Set ℝ}
    (hg : LocallySmoothOn g J) {c : ℝ} (hc : 0 < c)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hmaps : MapsTo φ J' J) :
    LocallySmoothOn (fun t => scaleMetric c hc (g (φ t))) J' := by
  let Φ : ℝ × M → ℝ × M := fun z => (φ z.1, z.2)
  have hΦ : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ Φ :=
    (hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  intro p hp
  obtain ⟨U, hU, l, hl, heq⟩ := hg (Φ p) ⟨hmaps hp.1, hp.2⟩
  refine ⟨Φ ⁻¹' U, hΦ.continuous.continuousAt.preimage_mem_nhds hU,
    fun z => c • l (Φ z), ?_, ?_⟩
  · exact contMDiffOn_const.smul_bundle
      (hl.comp hΦ.contMDiffOn (fun _ hz => hz))
  · intro z hz hzs
    change c • l (Φ z) = c • (g (φ z.1)).inner z.2
    rw [heq (Φ z) hz ⟨hmaps hzs.1, hzs.2⟩]

end RicciFlow.Geometry.Metric.Family
