/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashActualFloor
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeCap

/-! # A true small-age kernel cap at every regular earlier point

The source constant precedes the earlier time and both chart families.
The only mass premise is full mass under the actual moving-pole transition
law of the original earlier atlas; its potential floors are proved from the
same original closed representatives.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u v w
attribute [local instance] borelOf
local notation "physicalRows[" P "," σ "]" =>
  (fun o : Option ℕ => ClosedNoncollapsedLimitPresentation.originalOpenPairs P (Option.map σ o))
local notation "physicalMaps[" P "," σ "]" =>
  Correspondence.reindex (ClosedNoncollapsedLimitPresentation.originalOpenComparison P)
    (Option.map σ)

/-- An actual original closed presentation supplies the kernel cap on every
native regular chart from full earlier original-atlas mass. No limiting
floor, regular-point cap or law domination is postulated. -/
theorem original_regular_kernel_cap_from_full_mass_earlier_atlas
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (z : (P.originalOpenPairs none).flow.SpaceTime) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (τ : (P.originalOpenPairs none).times) (_before : (τ : ℝ) < (z.time : ℝ)),
        (z.time : ℝ) - τ < 1 / 4 → 4 * Real.pi * ((z.time : ℝ) - τ) ≤ 1 →
        ∀ {ι : Type w}
          (K : ι → ConvergenceChart (physicalRows[P,σ]) (physicalMaps[P,σ]) ∅)
          (ht : ∀ i, (τ : ℝ) ∈ interior (K i).lim.times),
          (P.originalOpenPairs none).flow.kernel τ z.time _before.le z.point
            (⋃ i, range ((K i).lim.slice ⟨τ.val, interior_subset (ht i)⟩)) = 1 →
          ∀ (φ : (P.originalOpenPairs none).flow.RegularChart)
            (_hτφ : (τ : ℝ) ∈ φ.openTimes) (p : φ.Carrier),
            (P.originalOpenPairs none).flow.regularPartHeatKernel z
              (φ.toSpaceTime (p, ⟨τ.val,_hτφ.1⟩)) ≤
                Real.exp (C - (Module.finrank ℝ E : ℝ) / 2 *
                  Real.log (4 * Real.pi * ((z.time : ℝ) - τ))) := by
  obtain ⟨C, hC, hfloor⟩ :=
    original_transition_potential_floor_at_atlas_points P full conc pole σ hσ z
  refine ⟨C, hC, ?_⟩
  intro τ before hgap hsmall ι K ht mass φ hτφ p
  have hI : (P.originalOpenPairs none).times.OrdConnected := by
    rw [P.originalOpenPairs_times full none]
    exact ordConnected_Iio
  have hIl : ∀ t ∈ (P.originalOpenPairs none).times,
      ∃ s ∈ (P.originalOpenPairs none).times, s < t := by
    intro t ht
    have ht' : t < h := (congrArg (fun A : Set ℝ => t ∈ A)
      (P.originalOpenPairs_times full none)).mp ht
    refine ⟨t - 1, ?_, by linarith⟩
    apply (congrArg (fun A : Set ℝ => t - 1 ∈ A)
      (P.originalOpenPairs_times full none)).mpr
    change t - 1 < h
    linarith
  exact regular_kernel_cap_of_full_mass_chart_floors hI hIl φ z hτφ before
    (fun i => (K i).lim) (fun i => interior_subset (ht i))
    (fun i q => hfloor (K i) τ (ht i) before hgap hsmall q) mass p

end RicciFlow.VolumeDichotomy.Closing
