/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedClockRadiusPhaseAcrossChartChanges
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasRadiusDistance
import RicciFlow.Bamler.Spacetime.FlowBox

/-! # The phase of the actual original radius on a surviving physical clock path -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Along a surviving physical clock path covered by the prescribed convergence atlas,
the capped original radius has the same time modulus across all chart transitions.
The radius function and the original subsequence stay fixed. -/
theorem original_radius_phase_modulus_on_covered_clock
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (R : (P.originalOpenPairs none).flow.SpaceTime → ℝ≥0∞)
    (identify : ∀ j (x : (K j).lim.Carrier) (u : (K j).lim.times),
      R ((K j).lim.toSpaceTime (x, u)) = P.originalAncientChartRadius σ (K j) u x)
    {r : ℝ} (rp : 0 < r) :
    let A := P.original_strict_past_setting full conc
    let S := regularSpacetime A.ordConnected_times (P.originalOpenPairs_nontrivial full)
      A.regularPartsCompatible' none
    ∀ (p : (P.originalOpenPairs none).flow.regularPart) (a b : ℝ),
      uIcc a b ⊆ S.survivalTimes p →
      (∀ q ∈ uIcc a b, ∃ j, ∃ x : (K j).lim.Carrier, ∃ ht : q ∈ interior (K j).lim.times,
        (K j).lim.toSpaceTime (x, ⟨q, interior_subset ht⟩) = (S.survivalPoint p q).val) →
      let F (s : ℝ) := characteristicRadiusPhase r (R (S.survivalPoint p s).val)
      |F a - F b| ≤ (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1)) / (3 * r ^ 2) * |a - b| := by
  intro A S p a b survives covered F
  apply clock_modulus_of_local_comparisons F _ a b
  intro q hq
  obtain ⟨j,x,ht,hit⟩ := covered q hq
  let φ := (K j).lim
  obtain ⟨l,u,here,near,band⟩ := exists_Icc_mem_subset_of_mem_nhds (isOpen_interior.mem_nhds ht)
  let J := Icc l u
  have toOpen {s : ℝ} (hs : s ∈ J) : s ∈ φ.openTimes :=
    ⟨interior_subset (band hs),mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (band hs))⟩
  have original : S.survivalPoint p q = φ.toRegularPartChart (x,⟨q,toOpen here⟩) :=
    Subtype.ext hit.symm
  have inChart {s : ℝ} (hs : s ∈ uIcc a b) (sj : s ∈ J) :
      F s = characteristicRadiusPhase r (P.originalAncientChartRadius σ (K j) s x) := by
    have eq := RicciFlowSpacetime.survivalPoint_eq_chart (𝓢 := S) ⟨φ,rfl⟩
      (survives hq) (toOpen here) original (survives hs) (toOpen sj)
    have same : (S.survivalPoint p s).val = φ.toSpaceTime (x,⟨s,interior_subset (band sj)⟩) :=
      congrArg Subtype.val eq
    change characteristicRadiusPhase r (R (S.survivalPoint p s).val) = _
    rw [same,identify]
  refine ⟨interior J,isOpen_interior,mem_interior_iff_mem_nhds.mpr near,?_⟩
  intro s hs t ht
  have sJ := interior_subset hs.2
  have tJ := interior_subset ht.2
  rw [inChart hs.1 sJ,inChart ht.1 tJ]
  exact P.original_ancient_chart_radius_phase_time_modulus full conc σ (K j)
    (here.1.trans here.2) band x rp ⟨t,tJ⟩ ⟨s,sJ⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
