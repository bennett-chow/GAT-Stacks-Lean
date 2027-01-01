/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMaximalPhysicalRegularCharacteristic
import RicciFlow.VolumeDichotomy.ClosedUniformPhysicalPathsAtActualChartPoints
import RicciFlow.VolumeDichotomy.ClosedPhysicalConvergenceChartLocus
import RicciFlow.VolumeDichotomy.ClosedFiniteLifetimeEscapesCoveredCompacts
import RicciFlow.VolumeDichotomy.ClosedPhysicalCharacteristicPotentialAcrossCharts

/-! # Escape of a maximal physical path from every compact in the prescribed chart locus -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
  {a b : ℝ} (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
  (σ : ℕ → ℕ) (W : ℝ)
local notation "R" => restrictFamily P.poleRows (Ioo a b) none

/-- Leaving the maximal physical time domain forces escape from every compact
subset of the prescribed chart locus. A trajectory may change charts arbitrarily
often before this time. The same statement treats forward and backward exits. -/
theorem maximal_physical_path_escapes_chart_compacts (hb : b ≤ 0) (hσ : StrictMono σ)
    {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H) {I : Set ℝ} (op : IsOpen I)
    (pre : IsPreconnected I) (c : ℝ → (R).flow.regularPart) {s : ℝ} (si : s ∈ I)
    (sol : ∀ q ∈ I, P.HasPhysicalCharacteristicAt htimes σ W c q)
    (maximal : ∀ (J : Set ℝ) (d : ℝ → (R).flow.regularPart), IsOpen J → IsPreconnected J →
      s ∈ J → d s = c s → (∀ q ∈ J, P.HasPhysicalCharacteristicAt htimes σ W d q) → J ⊆ I)
    {r : ℝ} (outside : r ∉ I) {C : Set (R).flow.regularPart} (compact : IsCompact C)
    (covered : C ⊆ P.physicalConvergenceChartLocus a b σ) :
    ∀ᶠ q in 𝓝[I] r, c q ∉ C := by
  apply closedRegularPath_escapes_covered_compact c I r compact
  intro z hz
  obtain ⟨K,v,t,ht,eq⟩ := covered hz
  obtain ⟨δ,pos,neigh⟩ := P.uniform_physical_characteristics_near_chart_point hb htimes σ hσ W
    K ⊤ ht (⟨v,by trivial⟩ : (⊤ : Opens K.lim.Carrier))
  let U := {w : (R).flow.regularPart | ∃ d : ℝ → (R).flow.regularPart,
    d (w.val.time : ℝ) = w ∧ ∀ q ∈ Ioo ((w.val.time : ℝ)-δ) ((w.val.time : ℝ)+δ),
      P.HasPhysicalCharacteristicAt htimes σ W d q}
  have hood : U ∈ 𝓝 z := eq ▸ neigh
  refine ⟨U,hood,closedRegularPath_avoids_uniform_neighborhood
    (fun q d => P.HasPhysicalCharacteristicAt htimes σ W d q) c outside ?_ U pos ?_⟩
  · intro J d oj pj ds y yi yj hit
    exact (closedRegularPath_absorbs_rebased_interval _
      (P.physical_characteristicAt_congr htimes σ W)
      (fun S _ => P.physical_characteristic_eqOn_of_meeting htimes σ W hb hσ conc S)
      op pre c si sol maximal oj pj d ds yi yj hit).1
  · intro y yi hy
    obtain ⟨d,de,ds⟩ := hy
    have clock := P.physical_characteristicAt_time htimes σ W c y (sol y yi)
    rw [clock] at de ds
    exact ⟨d,de,ds⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
