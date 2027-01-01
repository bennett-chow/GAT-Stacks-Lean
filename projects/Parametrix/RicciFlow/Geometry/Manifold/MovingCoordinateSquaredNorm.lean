/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.MovingCoordinateDrift
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Fixed-point time differentiation of an actual squared-normal-coordinate phase -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
namespace RicciFlow.Geometry.Manifold
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Y : (ℝ × M) × F → M}

/-- If an actual geometric phase becomes the Euclidean squared norm in a
genuine moving chart, its fixed-point time derivative is exactly minus twice
the pairing of the normal vector with the actual inverse-defined drift. -/
theorem MovingCoordinateChart.squared_norm_time_derivative
    (d : MovingCoordinateChart (I := I) Y) {S : ℝ × (M × M) → ℝ}
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ S d.graph.target)
    (hnorm : EqOn (S ∘ d.graph) (fun q : (ℝ × M) × F => ‖q.2‖ ^ 2) d.graph.source)
    {q : (ℝ × M) × F} (hq : q ∈ d.graph.source) :
    deriv (fun t => S (t, q.1.2, Y q)) q.1.1 = -2 * ⟪q.2, d.drift q⟫_ℝ := by
  have hc := d.time_chain_rule hq
    (hS.contMDiffAt (d.graph.open_target.mem_nhds (d.graph.map_source hq)))
  have heTime : (fun t => (S ∘ d.graph) ((t, q.1.2), q.2)) =ᶠ[𝓝 q.1.1]
      (fun _ => ‖q.2‖ ^ 2) := by
    have ht : ∀ᶠ t in 𝓝 q.1.1, ((t, q.1.2), q.2) ∈ d.graph.source :=
      ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
        (d.graph.open_source.mem_nhds hq)
    filter_upwards [ht] with t ht
    exact hnorm ht
  have heVector : (fun v => (S ∘ d.graph) (q.1, v)) =ᶠ[𝓝 q.2] (fun v => ‖v‖ ^ 2) := by
    have hv : ∀ᶠ v in 𝓝 q.2, (q.1, v) ∈ d.graph.source :=
      (continuous_const.prodMk continuous_id).continuousAt (d.graph.open_source.mem_nhds hq)
    filter_upwards [hv] with v hv
    exact hnorm hv
  rw [heTime.deriv_eq, deriv_const, heVector.fderiv_eq, fderiv_norm_sq_apply] at hc
  simpa only [smul_apply, innerSL_apply_apply, two_smul, two_mul, add_apply,
    zero_sub, neg_mul] using hc

end RicciFlow.Geometry.Manifold
