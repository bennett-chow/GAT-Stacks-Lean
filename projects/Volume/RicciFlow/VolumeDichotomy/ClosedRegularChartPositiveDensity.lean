/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionDensity
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric

/-! # Lower bounds for the actual density on compact regular spacetime sets

Strict chart-interior times have both earlier and later chart times. The
strong maximum principle for the distinguished density and full support give
positivity. Spacetime continuity makes the bound uniform on each compact.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u

/-- The distinguished density has a positive lower bound on a compact subset
of a strict-interior chart. Locally uniform convergence gives a common
lower bound there for all sufficiently late comparison densities. -/
theorem closedRegularChart_eventual_positive_density {I : Set ℝ} (Q : MetricFlowPair.{u} I)
    (hI : Q.times.OrdConnected) (φ : Q.flow.RegularChart) (k : ℕ → ℝ × φ.Carrier → ℝ)
    (hc : TendstoLocallyUniformlyOn k (pullFun φ id (nonterminalDensity hI Q.conjugate)) atTop
      {z | z.1 ∈ interior φ.times}) (C : Set (ℝ × φ.Carrier)) (hC : IsCompact C)
    (hin : ∀ z ∈ C, z.1 ∈ interior φ.times) :
    ∃ m > 0, (∀ z ∈ C, m ≤ pullFun φ id (nonterminalDensity hI Q.conjugate) z) ∧
      ∀ᶠ i in atTop, ∀ z ∈ C, m ≤ k i z := by
  rcases C.eq_empty_or_nonempty with he | hne
  · subst C
    exact ⟨1, zero_lt_one, by simp, by simp⟩
  let w := pullFun φ id (nonterminalDensity hI Q.conjugate)
  have hcont : ContinuousOn w C := fun z hz =>
    (RegularChart.continuousAt_pullFun_nonterminalDensity hI Q.conjugate φ
      (hin z hz)).continuousWithinAt
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne hcont
  have H := mem_interior_iff_mem_nhds.mp (hin z hz)
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp H
  obtain ⟨s, hls, hst⟩ := exists_between hl
  obtain ⟨q, htq, hqr⟩ := exists_between hr
  let t : φ.times := ⟨z.1, mem_of_mem_nhds H⟩
  have hpos : 0 < w z := by
    change 0 < pullFun φ id (nonterminalDensity hI Q.conjugate) z
    have ht : z.1 ∈ φ.times := mem_of_mem_nhds H
    simp only [SmoothConvergence.pullFun, dite_eq_left ht, id_eq]
    exact nonterminalDensity_pos_of_mem_regularPart Q hI
      ⟨φ, mem_nhdsWithin_of_mem_nhds H, (z.2, t), rfl⟩
      ⟨s, φ.times_subset (hsub ⟨hls, hst.trans hr⟩), hst⟩
      ⟨q, φ.times_subset (hsub ⟨hl.trans htq, hqr⟩), htq⟩
  have hm (y : ℝ × φ.Carrier) (hy : y ∈ C) : w z ≤ w y := isMinOn_iff.mp hmin y hy
  have hhalf := half_pos hpos
  refine ⟨w z / 2, hhalf, fun y hy => (half_le_self hpos.le).trans (hm y hy), ?_⟩
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).mp
    (hc.mono (show C ⊆ {y | y.1 ∈ interior φ.times} from fun y hy => hin y hy))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (w z / 2) hhalf] with i hi y hy
  have hy' := hi y hy
  change dist (w y) (k i y) < w z / 2 at hy'
  rw [Real.dist_eq, abs_lt] at hy'
  linarith only [hy'.2, hm y hy]

end RicciFlow.VolumeDichotomy
