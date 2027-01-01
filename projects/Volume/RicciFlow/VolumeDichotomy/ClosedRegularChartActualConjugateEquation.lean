/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceDensitySmoothness

/-! # The actual limiting conjugate heat equation on each regular window -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Around each strict-interior time the density of the distinguished measure
solves the classical conjugate heat equation on the entire chart carrier. -/
theorem closedRegularChart_actual_conjugate_heat_near {I : Set ℝ} {F : MetricFlow I}
    (hI : I.OrdConnected) (μ : F.ConjugateHeatFlow) (φ : F.RegularChart)
    {t : ℝ} (ht : t ∈ interior φ.times) :
    let v := pullFun φ id (nonterminalDensity hI μ)
    ∃ l r : ℝ, l < t ∧ t < r ∧ Icc l r ⊆ interior φ.times ∧
      IsConjugateHeatOn φ.metric l r (fun s x => v (s,x)) := by
  intro v
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds ht)
  have hφ := hsub.trans interior_subset
  have hJ : Ioo a b ⊆ nonterminalTimes I := by
    intro q hq
    obtain ⟨s, hqs, hsb⟩ := exists_between hq.2
    exact ⟨φ.times_subset (hφ hq), s, φ.times_subset (hφ ⟨hq.1.trans hqs, hsb⟩), hqs⟩
  obtain ⟨c, d, hct, htd, _, hPDE⟩ := φ.exists_isConjugateHeatOn_chartConjugateDensity
    nonterminalTimes_subset (ordConnected_nonterminalTimes hI)
    (μ.restrict F nonterminalTimes_subset) hJ hφ ⟨ha, hb⟩
  obtain ⟨l, hl, hlt⟩ := exists_between (max_lt ha hct)
  obtain ⟨r, htr, hr⟩ := exists_between (lt_min hb htd)
  have hin : Icc l r ⊆ Ioo a b := fun q hq =>
    ⟨(max_lt_iff.mp hl).1.trans_le hq.1, hq.2.trans_lt (lt_min_iff.mp hr).1⟩
  refine ⟨l, r, hlt, htr, hin.trans hsub, (hPDE.mono (max_lt_iff.mp hl).2.le
    (lt_min_iff.mp hr).2.le).congr ?_⟩
  intro q hq
  funext x
  have hwin := hin hq
  have htime := hφ hwin
  have ho : q ∈ φ.openTimes := ⟨htime, mem_nhdsWithin_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp (hsub hwin))⟩
  obtain ⟨s, hqs, hsb⟩ := exists_between hwin.2
  simp only [v, SmoothConvergence.pullFun, dite_eq_left htime, id_eq]
  exact (regularPartConjugateDensity_toSpaceTime_eq_of_lt nonterminalTimes_subset
    (ordConnected_nonterminalTimes hI) (μ.restrict F nonterminalTimes_subset) φ ho
    (hJ hwin) (hJ ⟨hwin.1.trans hqs, hsb⟩) hqs x).symm

/-- In the original physical time coordinate the density solves
`∂ₜv = −Δv + Rv` at every interior chart point. -/
theorem closedRegularChart_actual_density_conjugate_equation {I : Set ℝ} {F : MetricFlow I}
    (hI : I.OrdConnected) (μ : F.ConjugateHeatFlow) (φ : F.RegularChart)
    {t : ℝ} (ht : t ∈ interior φ.times) (x : φ.Carrier) :
    let v := pullFun φ id (nonterminalDensity hI μ)
    HasDerivAt (fun r => v (r,x))
      (-(laplacian (LeviCivita (φ.metric t)) (φ.metric t) (fun y => v (t,y)) x -
        metricScalarAt (φ.metric t) x * v (t,x))) t := by
  intro v
  obtain ⟨l, r, hl, hr, hw, hPDE⟩ := closedRegularChart_actual_conjugate_heat_near hI μ φ ht
  exact ((φ.isRicciFlowOn.isConjugateHeatOn_iff
    (Ioo_subset_Icc_self.trans (hw.trans interior_subset))).mp hPDE).2.2.2 _ ⟨hl,hr⟩ x

end RicciFlow.VolumeDichotomy
