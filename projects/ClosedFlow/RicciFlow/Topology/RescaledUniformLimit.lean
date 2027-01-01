/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Module.Basic

/-! # Uniform concentration of a continuous function on shrinking bounded sets -/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace RicciFlow.Topology
variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F]

/-- Continuity at the origin gives uniform convergence along any vanishing
scalar dilation of a bounded set, with a separate vanishing scalar parameter. -/
theorem tendstoUniformlyOn_rescaled_of_continuousAt
    {f : ℝ × E → F} (hf : ContinuousAt f (0, 0)) {l : Filter ι}
    {u r : ι → ℝ} (hu : Tendsto u l (𝓝 0)) (hr : Tendsto r l (𝓝 0))
    {S : Set E} {C : ℝ} (hS : ∀ v ∈ S, ‖v‖ ≤ C) :
    TendstoUniformlyOn (fun i v => f (u i, r i • v)) (fun _ => f (0, 0)) l S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hf ε hε
  have hb : Tendsto (fun i => max ‖u i‖ (‖r i‖ * C)) l (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, zero_mul, max_self] using hu.norm.max (hr.norm.mul_const C)
  filter_upwards [hb.eventually (gt_mem_nhds hδ)] with i hi v hv
  have hdist : dist (u i, r i • v) (0, 0) < δ := by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, norm_smul]
    exact (max_le_max le_rfl (mul_le_mul_of_nonneg_left (hS v hv) (norm_nonneg _))).trans_lt hi
  simpa only [dist_comm] using hd hdist

end RicciFlow.Topology
