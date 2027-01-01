/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Uniform eventual properties on a shrinking bounded set -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Topology
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every property true near zero holds uniformly on a bounded set after a
scalar dilation tending to zero. The property need not itself be continuous. -/
theorem eventually_forall_smul_of_eventually_zero
    {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    {P : E → Prop} (hP : ∀ᶠ v in 𝓝 (0 : E), P v)
    {S : Set E} {C : ℝ} (hS : ∀ v ∈ S, ‖v‖ ≤ C) :
    ∀ᶠ i in l, ∀ v ∈ S, P (r i • v) := by
  obtain ⟨δ, hδ, hδP⟩ := Metric.mem_nhds_iff.mp hP
  have ht : Tendsto (fun i => ‖r i‖ * C) l (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, zero_mul] using hr.norm.mul_const C
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with i hi v hv
  apply hδP
  rw [Metric.mem_ball, dist_zero_right, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hS v hv) (norm_nonneg _)).trans_lt hi

end RicciFlow.Topology
