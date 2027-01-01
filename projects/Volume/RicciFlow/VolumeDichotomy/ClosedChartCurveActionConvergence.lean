/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedComparisonChartRicciSlab
import RicciFlow.VolumeDichotomy.UniformCurvatureTransfer
import RicciFlow.Geometry.Metric.Convergence.UniformQuadraticBounds
import RicciFlow.VolumeDichotomy.PengLuInteriorCompactness
import RicciFlow.Bamler.MetricFlow.Lemma923ChartCarrier
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # Uniform convergence of scalar plus bounded kinetic energy on a compact chart set -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- On one tail the physical chart metrics compare scalar plus kinetic energy on the
whole compact slab, uniformly over all vectors of bounded limit-metric energy. -/
theorem closedChart_eventually_scalar_kinetic_energy_le (K : ConvergenceChart P C J)
    {l u : ℝ} (hu : l < u) (band : Icc l u ⊆ K.lim.times)
    (W : Opens K.lim.Carrier) [SigmaCompactSpace W] {D : Set W} (compact : IsCompact D)
    (B : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in atTop, ∃ he : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart i).dim) ∞ (K.toCarrier i),
      ∀ t ∈ Icc l u, ∀ x ∈ D, ∀ v : TangentSpace (𝓡 K.lim.dim) x,
        let g := (K.lim.metric t).restrictOpen W
        let gs := (localPullMetric ((K.chart i).metric t) (K.toCarrier i) he).restrictOpen W
        g.inner x v v ≤ B → metricScalarAt gs x + gs.inner x v v ≤
          metricScalarAt g x + g.inner x v v + ε := by
  obtain ⟨o,he,slabs⟩ := closedChart_exists_ricci_slab_tail K hu band
  let g := fun t => (K.lim.metric t).restrictOpen W
  let G := fun n t => (localPullMetric ((K.chart (n+o)).metric t) (K.toCarrier (n+o))
    (he n)).restrictOpen W
  obtain ⟨_,lim,conv⟩ := slabs W
  have flow := (K.lim.isRicciFlowOn.mono band).restrictOpen W
  have jets := (flow.locallySmooth l (left_mem_Icc.mpr hu.le) u
    (right_mem_Icc.mpr hu.le) hu.le).contMDiffOn
  let δ := (ε/2)/(|B|+1)
  have hδ : 0 < δ := div_pos (half_pos pos) (by positivity)
  have sc := eventually_uniform_scalar_Rm_lt (g l) g G hu.le jets compact
    (conv (g l) D compact 2) (half_pos pos)
  have qu := eventually_quadratic_bounds_on_time_window isCompact_Icc compact
    lim.smoothMetric.metricTensor_cont (conv (g l) D compact 0) hδ
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (sc.and qu)
  apply eventually_atTop.mpr
  refine ⟨n₀+o,fun i hi => ?_⟩
  obtain ⟨n,rfl⟩ : ∃ n, i = n+o := ⟨i-o, (Nat.sub_add_cancel (by omega)).symm⟩
  obtain ⟨hs,hq⟩ := hn n (by omega)
  refine ⟨he n,?_⟩
  intro t ht x hx v g' gs bound
  have hcurv := (abs_lt.mp (hs t ht x hx).1).2
  have hspeed := (hq t ht x hx v).2
  change (G n t).inner x v v ≤ (1+δ)*(g t).inner x v v at hspeed
  have hbound : δ * (g t).inner x v v ≤ ε/2 := calc
    _ ≤ δ * (|B|+1) := mul_le_mul_of_nonneg_left (by
      linarith only [show (g t).inner x v v ≤ B from bound, le_abs_self B]) hδ.le
    _ = ε/2 := div_mul_cancel₀ _ (by positivity)
  change metricScalarAt (G n t) x + (G n t).inner x v v ≤
    metricScalarAt (g t) x + (g t).inner x v v + ε
  linarith only [hcurv,hspeed,hbound]

end RicciFlow.VolumeDichotomy
