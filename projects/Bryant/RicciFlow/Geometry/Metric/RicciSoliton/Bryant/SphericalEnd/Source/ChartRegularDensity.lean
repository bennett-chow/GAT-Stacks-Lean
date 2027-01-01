/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionDensity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartJointDensity

/-! # Jointly smooth, strictly positive distinguished densities on interior charts

The local classical conjugate heat solution equals the canonical nonterminal
density. We retain its full joint smoothness in the local identification used
by the native proof of continuity in Bamler II, Theorem 9.24.
-/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.MetricFlow
universe u
attribute [local instance] borelOf borelSpace_borelOf
open SmoothConvergence

/-- A nonterminal density is positive at every chart point strictly interior
in physical time, for the distinguished flow of a fully supported pair. -/
theorem RegularChart.pullFun_nonterminalDensity_pos {I : Set ℝ} (P : MetricFlowPair.{u} I)
    (hI : P.times.OrdConnected) (φ : P.flow.RegularChart) {z : ℝ × φ.Carrier}
    (ht : z.1 ∈ interior φ.times) :
    0 < pullFun φ id (nonterminalDensity hI P.conjugate) z := by
  have hnh : φ.times ∈ 𝓝 z.1 := mem_interior_iff_mem_nhds.mp ht
  obtain ⟨a,b,hab,hwin⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnh
  obtain ⟨a',ha',hat⟩ := exists_between hab.1
  obtain ⟨b',htb,hb'⟩ := exists_between hab.2
  have ha : a' ∈ P.times := φ.times_subset (hwin ⟨ha',hat.trans hab.2⟩)
  have hb : b' ∈ P.times := φ.times_subset (hwin ⟨hab.1.trans htb,hb'⟩)
  have ht' : z.1 ∈ φ.openTimes := ⟨interior_subset ht,mem_nhdsWithin_of_mem_nhds hnh⟩
  simp only [SmoothConvergence.pullFun,dite_eq_left ht'.1,id_eq]
  exact nonterminalDensity_pos_of_mem_regularPart P hI (φ.slice_mem_regularPart ht' z.2)
    ⟨a',ha,hat⟩ ⟨b',hb,htb⟩

end Bamler.MetricFlow
