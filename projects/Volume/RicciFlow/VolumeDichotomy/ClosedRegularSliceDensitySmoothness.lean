/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity
import RicciFlow.Bamler.MetricFlow.Lemma923MapStageDensityHyp

/-! # Smoothness of the canonical density at regular interior times -/

noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

/-- The density glued on the regular set agrees near each strict-interior
point with the chart's classical solution of the conjugate heat equation. -/
theorem closedRegularChart_density_smooth_on_interior {I : Set ℝ} {F : MetricFlow I}
    (hI : I.OrdConnected) (μ : F.ConjugateHeatFlow) (φ : F.RegularChart) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞ (pullFun φ id (nonterminalDensity hI μ))
      {z | z.1 ∈ interior φ.times} := by
  intro z hz
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp (show z.1 ∈ interior φ.times from hz))
  have hJ : Ioo a b ⊆ nonterminalTimes I := by
    intro t ht
    obtain ⟨s, hts, hsb⟩ := exists_between ht.2
    exact ⟨φ.times_subset (hsub ht), s,
      φ.times_subset (hsub ⟨ht.1.trans hts, hsb⟩), hts⟩
  obtain ⟨c, d, hc, hd, _, hPDE⟩ := φ.exists_isConjugateHeatOn_chartConjugateDensity
    nonterminalTimes_subset (ordConnected_nonterminalTimes hI)
    (μ.restrict F nonterminalTimes_subset)
    hJ hsub ⟨ha, hb⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply (hPDE.jointSmooth.contMDiffAt (prod_mem_nhds (Ioo_mem_nhds hc hd) univ_mem)
    (x := z)).congr_of_eventuallyEq
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds ha hb) (univ_mem (α := φ.Carrier))] with q hq
  have hq' : q.1 ∈ Ioo a b := hq.1
  have htime := hsub hq'
  have ho : q.1 ∈ φ.openTimes := ⟨htime, mem_nhdsWithin_of_mem_nhds
    (mem_of_superset (Ioo_mem_nhds hq'.1 hq'.2) hsub)⟩
  obtain ⟨s, hts, hsb⟩ := exists_between hq'.2
  simp only [SmoothConvergence.pullFun, dite_eq_left htime, id_eq]
  exact regularPartConjugateDensity_toSpaceTime_eq_of_lt nonterminalTimes_subset
    (ordConnected_nonterminalTimes hI) (μ.restrict F nonterminalTimes_subset) φ ho (hJ hq')
    (hJ ⟨hq'.1.trans hts, hsb⟩) hts q.2

end RicciFlow.VolumeDichotomy
