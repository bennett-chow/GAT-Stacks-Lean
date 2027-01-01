/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedInteriorPoleTransportToOriginalLaw
import RicciFlow.VolumeDichotomy.BoundedTransportRetainsBallMass
import RicciFlow.VolumeDichotomy.RegularSliceComparison

/-! # Interior heat near arbitrary centers in the original terminal measure -/
noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy
namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- At any fixed time at or before the pole, late original rows already
contain the entire backward interval needed for their terminal probability. -/
theorem eventually_sliceKernel_probability_at_physical_time (t : ℝ) (before : t ≤ h) :
    ∀ᶠ i in atTop, IsProbabilityMeasure (P.sliceKernel t i) := by
  have depth := (tendsto_natCast_atTop_atTop (R := ℝ)).comp P.depth_tendsto
  filter_upwards [depth.eventually_ge_atTop (-t)] with i large
  change -t ≤ (P.depth i : ℝ) at large
  have mem : t ∈ (closedPoleSlab (P.depth i) h hh).carrier :=
    ⟨by change -((P.depth i : ℝ) + 1) ≤ t; linarith, before⟩
  have top : h ∈ (closedPoleSlab (P.depth i) h hh).carrier := ⟨mem.1.trans before, le_rfl⟩
  have kernel := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
    ordConnected_Icc (P.ricciFlow i).locallySmooth (c := t)
  exact (kernel mem h top before).isProbabilityMeasure_conjugate le_rfl before le_rfl (P.pole i)

/-- A lower mass bound for the interior kernel on a physical ball gives half the
mass in the original terminal law on a larger ball. Its radius is chosen before
the earlier time, extraction, closed row, or spatial center. -/
theorem exists_original_terminal_mass_radius_for_all_retained_centers
    (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h) {H : ℝ≥0}
    (conc : Q.flow.IsHConcentrated H) (b : ℝ) (times : ∀ o, b ∈ (P.poleRows o).times)
    (xs : ∀ o, (P.poleRows o).flow.Slice ⟨b, times o⟩)
    (points : P.comparison.PointConvergesWithin (fun o => ⟨b, times o⟩) xs ∅)
    (r β : ℝ) (hr : 0 < r) (hβ : 0 < β) :
    ∃ R : ℝ, 0 < R ∧ ∀ t < b, ∀ B : RetainedSliceProbabilityRows P.poleRows P.comparison t,
      ∀ᶠ n in atTop,
        let o := some (B.row n)
        let s := (⟨t, P.comparison.subset_domain o (B.live (some n))⟩ : (P.poleRows o).times)
        ∀ (ht : t ≤ b) (z : (P.poleRows o).flow.Slice s),
          β ≤ ((P.poleRows o).flow.kernel s ⟨b, times o⟩ ht (xs o)).real (ball z r) →
            β / 2 ≤ ((P.poleRows o).conjugate.probability s).toMeasure.real (ball z R) := by
  obtain ⟨D, bound⟩ := P.exists_uniform_transport_bound_for_interior_pole_on_retained_rows
    full pole conc b times xs points
  obtain ⟨R, positive, keep⟩ := exists_radius_retaining_mass_of_bounded_transport.{u} r β hr hβ D
  refine ⟨R, positive, ?_⟩
  intro t before B
  filter_upwards [bound t before B] with n hn
  dsimp only
  intro ht z mass
  exact keep _ _ z (hn ht) mass

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
