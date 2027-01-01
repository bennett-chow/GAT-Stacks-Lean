/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedComparisonChartRicciSlab
import RicciFlow.Geometry.Operator.Laplacian.FamilyRegularity
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket

/-! # Joint continuity of the regular-chart scalar Perelman bracket -/
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Geometry Bamler Bamler.MetricFlow
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy

/-- The actual regular-chart metric and a positive smooth density give joint
continuity of the scalar Perelman bracket. All spatial derivatives are the
native varying-metric operators; only an open earlier band is asserted. -/
theorem closedRegular_chart_scalar_bracket_continuous {I : Set ℝ} {F : MetricFlow.{u} I}
    (φ : F.RegularChart) (V : Opens φ.Carrier)
    {l r T : ℝ} (hlr : l < r) (hr : r < T) (ht : Icc l r ⊆ interior φ.times)
    (d : ℕ) (v : ℝ × φ.Carrier → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ v {z | z.1 ∈ interior φ.times})
    (hp : ∀ z : ℝ × φ.Carrier, z.1 ∈ interior φ.times → 0 < v z) :
    let g (t : ℝ) := (φ.metric t).restrictOpen V
    let f (t : ℝ) (x : V) := -Real.log (v (t,x.val)) -
      (d : ℝ) / 2 * Real.log (4*Real.pi*(T-t))
    ContinuousOn (fun z : ℝ × V => perelmanDifferentialBracket (g z.1)
      (T-z.1) (f z.1) z.2) (Ioo l r ×ˢ univ) := by
  intro g f
  let flow := (φ.isRicciFlowOn.mono (ht.trans interior_subset)).restrictOpen V
  let S : SolutionOn (RealTimeInterval.closed l r hlr.le) := { base.metric := g }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hlr flow
  have hk : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞
      (fun z : ℝ × V => v (z.1,z.2.val)) (Ioo l r ×ˢ univ) :=
    hv.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffOn
      (fun _ hz => ht (Ioo_subset_Icc_self hz.1))
  have hf : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ (uncurry f) (Ioo l r ×ˢ univ) := by
    intro z hz
    have hpositive := hp (z.1,z.2.val) (ht (Ioo_subset_Icc_self hz.1))
    have hlog := (Real.contDiffAt_log.mpr hpositive.ne').comp_contMDiffWithinAt
      (f := fun q : ℝ × V => v (q.1,q.2.val)) (x := z) (hk z hz)
    have hbase : 0 < 4 * Real.pi * (T-z.1) :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr (hz.1.2.le.trans_lt hr))
    have hb : ContMDiffWithinAt (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞
        (fun q : ℝ × V => 4*Real.pi*(T-q.1)) (Ioo l r ×ˢ univ) z :=
      contMDiffWithinAt_const.mul (contMDiffWithinAt_const.sub contMDiffWithinAt_fst)
    have hn := (Real.contDiffAt_log.mpr hbase.ne').comp_contMDiffWithinAt
      (f := fun q : ℝ × V => 4*Real.pi*(T-q.1)) (x := z) hb
    exact hlog.neg.sub (contMDiffWithinAt_const.mul hn)
  have hm := (flow.locallySmooth l (left_mem_Icc.mpr hlr.le) r
    (right_mem_Icc.mpr hlr.le) hlr.le).contMDiffOn_interior
  have hL := (contMDiffOn_laplacian_metricFamily g isOpen_Ioo hm isOpen_Ioo
    id contDiffOn_id (fun _ h => h) (u := f) hf).continuousOn
  have hgrad := gradient_norm_sq_continuousOn_family g hm f hf
  have hR : ContinuousOn (fun q : ℝ × V => metricScalarAt (g q.1) q.2)
      (Ioo l r ×ˢ univ) := by
    simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family, S,
      RealTimeInterval.closed] using
      hS.scalarCont.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  exact (((continuousOn_const.sub continuous_fst.continuousOn).mul
    (((continuousOn_const.mul hL).sub hgrad).add hR)).add hf.continuousOn).sub
      continuousOn_const

end RicciFlow.VolumeDichotomy
