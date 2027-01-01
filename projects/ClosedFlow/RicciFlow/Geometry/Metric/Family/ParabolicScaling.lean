/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Bundle.Section

/-!
# Parabolic transport of local smooth metric extensions

The local coefficient witnesses are pulled back by the affine time map and
multiplied by the positive metric scale. This preserves the exact endpoint
extension convention without a global collar or a Ricci equation off the slab.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set DifferentialGeometry Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exact local endpoint regularity survives positive parabolic rescaling. -/
theorem LocallySmoothOn.parabolic {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    LocallySmoothOn (fun s => scaleMetric c hc (g (t₀ + s / c)))
      ((fun s => t₀ + s / c) ⁻¹' J) := by
  intro p hp
  let F : ℝ × M → ℝ × M := fun z => (t₀ + z.1 / c, z.2)
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ F :=
    (contMDiff_const.add (contMDiff_fst.div_const c)).prodMk contMDiff_snd
  obtain ⟨U, hU, l, hl, heq⟩ := hg (F p) ⟨hp.1, hp.2⟩
  refine ⟨F ⁻¹' U, hF.continuous.continuousAt.preimage_mem_nhds hU,
    fun z => c • l (F z), ?_, ?_⟩
  · have hcomp := hl.comp hF.contMDiffOn (show MapsTo F (F ⁻¹' U) U from fun _ hz => hz)
    exact contMDiffOn_const.smul_bundle hcomp
  · intro z hz hzs
    exact congrArg (fun v => c • v) (heq (F z) hz ⟨hzs.1, hzs.2⟩)

end RicciFlow.Geometry.Metric.Family
