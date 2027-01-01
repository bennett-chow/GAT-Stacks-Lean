/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalRadiusAtTrajectoryEndpoint
import RicciFlow.VolumeDichotomy.ClosedOriginalRegularAnchorAtProportionalAge
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartRadius
import RicciFlow.VolumeDichotomy.ClosedOriginalPointedEntropyRadius

/-! # Moving positive heat ages certify finite accumulation points on the selected smooth locus -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- A sequence of actual chart poles may move in space and in time. If its pointed
entropies are above the dimensional threshold at ages bounded below, every spacetime
limit lies in the original selected smooth locus. All source representatives and
their rowwise radius bounds are constructed using the same comparison. -/
theorem exists_original_moving_endpoint_threshold_of_actual_entropy
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
      (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
      (_ : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
      (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) (_ : Q.HasSingletonSlice h)
      (σ : ℕ → ℕ) (_ : StrictMono σ)
      (_ : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full conc (σ ∘ κ) =
          P.originalSelectedSmoothLocus full conc σ),
      let C := ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅
      ∀ {ι : Type*} (K : ι → C) (A : ℕ → C) (x : (j : ℕ) → (A j).lim.Carrier)
        (t : (j : ℕ) → (A j).lim.times) (s : ℕ → (P.originalOpenPairs none).times),
      let F := (P.originalOpenPairs none).flow
      let z (j : ℕ) := (A j).lim.toSpaceTime (x j,t j)
      ∀ (limit : F.SpaceTime), Tendsto z atTop (𝓝 limit) → ∀ d : ℝ, 0 < d →
      (∀ j, d ≤ ((t j : ℝ) - s j)) → ∀ before : ∀ j, (s j : ℝ) < t j,
      (∀ j, F.kernel (s j) (z j).time (before j).le (z j).point
        (⋃ i : {i // (s j : ℝ) ∈ interior (K i).lim.times},
          range ((K i.val).lim.slice ⟨s j,interior_subset i.property⟩)) = 1) →
      (∀ j, -ε / 2 ≤ ambientPointedNashBefore Q full (P.originalOpenPoint none (z j))
        ⟨s j,before j⟩) → limit ∈ P.originalSelectedSmoothLocus full conc σ := by
  obtain ⟨ε,ep,reg⟩ := exists_original_radius_floor_of_pointed_nash_limit E N
  refine ⟨ε,ep,?_⟩
  intro h L hh Q P dim full conc pole σ hσ stable C ι K A x t s F z limit converge d dp gaps
    before mass high
  choose xs rows times _ using fun j =>
    P.original_chart_radius_open_representatives full σ hσ (A j) (x j) (t j)
  apply P.original_smooth_endpoint_of_uniform_positive_radius full conc pole σ hσ stable
    limit z converge xs rows (mul_pos ep (half_pos (Real.sqrt_pos.mpr dp)))
  intro j
  let js := {i : ι // (s j : ℝ) ∈ interior (K i).lim.times}
  have nash := (P.original_nash_limit_on_full_mass_ancient_atlas full conc σ hσ
    (fun i : js => K i.val) (s j) (fun i => i.property) (z j) (xs j) ∅ (rows j)
    (before j) pole (mass j)).1.2
  have anchor := high j
  rw [P.original_ambient_nash_eq_open_mean full (z j) (s j) (before j)] at anchor
  simp only [dim,Nat.cast_ofNat,show (4 : ℝ) / 2 = 2 by norm_num] at nash
  have floor := reg P σ hσ.tendsto_atTop (fun i => ((xs j i).time : ℝ))
    (fun i => (xs j i).point.val) (tendsto_const_nhds.congr' ((times j).mono fun i hi => hi.symm))
    (before j)
    (.of_forall fun i => (xs j i).time.2.2.2) anchor nash
  exact floor.mono fun i hi => le_trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (gaps j))
      zero_le_two) ep.le)) hi

end RicciFlow.VolumeDichotomy
