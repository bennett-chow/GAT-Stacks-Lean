/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.MovingCoordinateSlice
import RicciFlow.Geometry.Manifold.MovingTimeChain

/-! # The moving drift is exactly the inverse spatial differential of the actual time velocity -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace RicciFlow.Geometry.Manifold
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Y : (ℝ × M) × F → M}

/-- The genuine fixed-vector time velocity of the moving geometric point. -/
def MovingCoordinateChart.timeVelocity (_d : MovingCoordinateChart (I := I) Y)
    (q : (ℝ × M) × F) : TangentSpace I (Y q) :=
  mfderiv 𝓘(ℝ, ℝ) I (fun t => Y ((t, q.1.2), q.2)) q.1.1
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1.1).symm 1)

/-- The spatial differential sends the inverse-defined drift to the actual
time velocity. This identity is derived from the genuine fixed-point inverse curve. -/
theorem MovingCoordinateChart.pushforward_drift (d : MovingCoordinateChart (I := I) Y)
    {q : (ℝ × M) × F} (hq : q ∈ d.graph.source) :
    mfderiv 𝓘(ℝ, F) I (fun v => Y (q.1, v)) q.2
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm (d.drift q)) =
      d.timeVelocity q := by
  let x := Y q
  let u := fun t => d.inverse (t, q.1.2, x)
  let f := fun z : ℝ × F => Y ((z.1, q.1.2), z.2)
  have hqtarget : (q.1.1, q.1.2, x) ∈ d.graph.target := by
    have hh := d.graph.map_source hq
    change d.graph.toFun q ∈ _ at hh
    simpa only [d.graph_eq, x] using hh
  have huval : u q.1.1 = q.2 := d.inverse_forward hq
  have harg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F))
      ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × F => ((z.1, q.1.2), z.2)) :=
    (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
  have hfc := (d.forward_smooth.contMDiffAt (d.graph.open_source.mem_nhds hq)).comp
    (q.1.1, q.2) harg.contMDiffAt
  have hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) I f (q.1.1, u q.1.1) := by
    rw [huval]
    exact hfc.mdifferentiableAt (by simp)
  have htime : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
      (fun t : ℝ => (t, q.1.2, x)) := contMDiff_id.prodMk contMDiff_const
  have hud := ((d.inverse_smooth.contMDiffAt (d.graph.open_target.mem_nhds hqtarget)).comp
    q.1.1 htime.contMDiffAt).contDiffAt.differentiableAt (by simp)
  have hu : HasDerivAt u (deriv u q.1.1) q.1.1 := hud.hasDerivAt
  have hc := hf.mfderiv_comp_time_curve hu
  have heq : (fun t => f (t, u t)) =ᶠ[𝓝 q.1.1] (fun _ => x) := by
    have ht : ∀ᶠ t in 𝓝 q.1.1, (t, q.1.2, x) ∈ d.graph.target :=
      htime.continuous.continuousAt (d.graph.open_target.mem_nhds hqtarget)
    filter_upwards [ht] with t ht
    have he := d.graph.right_inv ht
    change d.graph.toFun (d.graph.invFun (t, q.1.2, x)) = (t, q.1.2, x) at he
    rw [d.inverse_eq ht, d.graph_eq] at he
    exact congrArg (fun z : ℝ × (M × M) => z.2.2) he
  have hvel : deriv u q.1.1 = -d.drift q := by
    simp only [MovingCoordinateChart.drift, neg_neg, u, x]
  rw [heq.mfderiv_eq, mfderiv_const] at hc
  simp only [ContinuousLinearMap.comp_zero, zero_apply] at hc
  rw [huval, hvel, map_neg, map_neg] at hc
  change (0 : TangentSpace I (Y q)) = d.timeVelocity q +
    -mfderiv 𝓘(ℝ, F) I (fun v => Y (q.1, v)) q.2
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm (d.drift q)) at hc
  exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hc.symm)).symm

/-- The original formula W = (D_v Y) inverse applied to partial_t Y holds
with the genuine continuous linear inverse of the actual slice derivative. -/
theorem MovingCoordinateChart.drift_eq_inverse_spatialDifferential
    (d : MovingCoordinateChart (I := I) Y) (q : (ℝ × M) × F) (hq : q ∈ d.graph.source) :
    d.drift q = (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2)
      ((d.spatialDifferential q hq).symm (d.timeVelocity q)) := by
  have hh := d.pushforward_drift hq
  rw [← d.spatialDifferential_apply q hq] at hh
  have hi := congrArg (fun v => (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2)
    ((d.spatialDifferential q hq).symm v)) hh
  simpa only [ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.apply_symm_apply] using hi

end RicciFlow.Geometry.Manifold
