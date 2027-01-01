/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedComparisonChartRicciSlab
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.SolitonDefectContinuity

/-! # Joint continuity of the normalized Ricci–Hessian defect on a regular chart -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Geometry Bamler Bamler.MetricFlow
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy

set_option maxHeartbeats 650000 in
-- The Ricci and Hessian sections use the same dependent tensor bundle on each slice.
/-- A positive smooth spacetime density defines a jointly continuous squared
soliton error on every compact time interval before the pole. The chart
supplies its own Ricci flow on the open spatial restriction. -/
theorem closedRegular_chart_soliton_defect_continuous {I : Set ℝ} {F : MetricFlow.{u} I}
    (φ : F.RegularChart) (W : Opens φ.Carrier)
    {l r T : ℝ} (hlr : l < r) (hr : r < T) (ht : Icc l r ⊆ interior φ.times)
    (d : ℕ) (v : ℝ × φ.Carrier → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ v {z | z.1 ∈ interior φ.times})
    (hp : ∀ z : ℝ × φ.Carrier, z.1 ∈ interior φ.times → 0 < v z) :
    let g (t : ℝ) := (φ.metric t).restrictOpen W
    let f (t : ℝ) (x : W) := -Real.log (v (t,x.val)) -
      (d : ℝ) / 2 * Real.log (4*Real.pi*(T-t))
    ContinuousOn (fun z : ℝ × W => normSq0S (g z.1) z.2 2 (metricRicciAt (g z.1) z.2 +
        hessTensorAt (g z.1) (f z.1) z.2 - (1/(2*(T-z.1))) • metricTensor0S (g z.1) z.2))
      (Icc l r ×ˢ univ) := by
  intro g f
  let flow := (φ.isRicciFlowOn.mono (ht.trans interior_subset)).restrictOpen W
  let S : SolutionOn (RealTimeInterval.closed l r hlr.le) := { base.metric := g }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hlr flow
  have hk : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞
      (fun z : ℝ × W => v (z.1,z.2.val)) (Icc l r ×ˢ univ) :=
    hv.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn
      (fun _ hz => ht hz.1)
  have hf : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ (uncurry f) (Icc l r ×ˢ univ) := by
    intro z hz
    have hlog := (Real.contDiffAt_log.mpr (hp (z.1,z.2.val) (ht hz.1)).ne').comp_contMDiffWithinAt
      (f := fun q : ℝ × W => v (q.1,q.2.val)) (x := z) (hk z hz)
    have hbase : 0 < 4 * Real.pi * (T-z.1) :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr (hz.1.2.trans_lt hr))
    have hb : ContMDiffWithinAt (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞
        (fun q : ℝ × W => 4*Real.pi*(T-q.1)) (Icc l r ×ˢ univ) z :=
      contMDiffWithinAt_const.mul (contMDiffWithinAt_const.sub contMDiffWithinAt_fst)
    have hn := (Real.contDiffAt_log.mpr hbase.ne').comp_contMDiffWithinAt
      (f := fun q : ℝ × W => 4*Real.pi*(T-q.1)) (x := z) hb
    exact hlog.neg.sub (contMDiffWithinAt_const.mul hn)
  have hRic : tensor0SFamilyContinuousOnSet 2 (Icc l r)
      (fun t x => metricRicciAt (g t) x) := by
    simpa only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      SolutionOn.family, S, RealTimeInterval.closed] using hS.ricciCont
  exact ricciHessian_shift_sq_continuousOn g (uniqueDiffOn_Icc hlr)
    (flow.locallySmooth l (left_mem_Icc.mpr hlr.le) r (right_mem_Icc.mpr hlr.le) hlr.le).contMDiffOn
    hS.smoothMetric.metricTensor_cont hRic f hf (fun t => 1/(2*(T-t)))
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun t ht => mul_ne_zero (by norm_num) (sub_pos.mpr (ht.2.trans_lt hr)).ne'))

end RicciFlow.VolumeDichotomy
