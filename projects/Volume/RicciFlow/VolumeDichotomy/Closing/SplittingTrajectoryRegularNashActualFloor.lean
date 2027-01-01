/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashSourceFloor
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashAgeSampling
import RicciFlow.VolumeDichotomy.ClosedOriginalJointPoleRepresentatives
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientMovingPoleKernel

/-! # The original uniform potential floor at actual earlier atlas points

One chosen joint lift supplies both the original source bound and the
moving-pole kernel limit on every prescribed chart. The earlier physical
point is fixed before choosing the source square-root age.
-/
noncomputable section
open Set Filter DifferentialGeometry MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.CheegerGromovCompactness Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy.Closing

local notation "physicalRows[" P "," σ "]" =>
  (fun o : Option ℕ => ClosedNoncollapsedLimitPresentation.originalOpenPairs P (Option.map σ o))
local notation "physicalMaps[" P "," σ "]" =>
  Correspondence.reindex (ClosedNoncollapsedLimitPresentation.originalOpenComparison P)
    (Option.map σ)

/-- The constant is chosen before every earlier slice and every actual
prescribed chart point. Neither a limiting potential floor nor integrability
is supplied as a new input. -/
theorem original_transition_potential_floor_at_atlas_points
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (z : (P.originalOpenPairs none).flow.SpaceTime) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K : ConvergenceChart (physicalRows[P,σ]) (physicalMaps[P,σ]) ∅)
        (s : ℝ) (hs : s ∈ interior K.lim.times) (_before : s < (z.time : ℝ)),
        (z.time : ℝ) - s < 1 / 4 → 4 * Real.pi * ((z.time : ℝ) - s) ≤ 1 →
        ∀ p : K.lim.Carrier,
          -C ≤ -Real.log ((P.originalOpenPairs none).flow.regularPartHeatKernel z
            (K.lim.toSpaceTime (p, ⟨s, interior_subset hs⟩))) -
              (Module.finrank ℝ E : ℝ) / 2 *
                Real.log (4 * Real.pi * ((z.time : ℝ) - s)) := by
  classical
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  obtain ⟨X, xs, base, hX, conv, agree⟩ :=
    P.original_joint_representatives_on_prescribed_rows conc σ hσ z
  have past : ((X none).time : ℝ) < h := by
    rw [base]
    change (z.time : ℝ) < h
    have hz := z.time.2
    exact (congrArg (fun A : Set ℝ => (z.time : ℝ) ∈ A)
      (P.originalOpenPairs_times full none)).mp hz
  obtain ⟨C, hC, floor⟩ :=
    P.eventually_original_convergent_row_potential_floor full conc pole X hX past
  refine ⟨C, hC, ?_⟩
  intro K s hs before hgap hsmall p
  let n : ℝ := Module.finrank ℝ E
  let T : ℕ → ℝ := fun i => (xs i).time
  let w (i : ℕ) : N :=
    if hi : s ∈ (K.chart i).times then
      (((K.chart i).slice ⟨s, hi⟩ (K.toCarrier i p))).val
    else P.pole (σ i)
  let k (i : ℕ) (τ : ℝ) :=
    heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
      (P.ricciFlow (σ i)).locallySmooth (xs i).point.val (xs i).time (w i) τ
  have hT : Tendsto T atTop (𝓝 (z.time : ℝ)) :=
    ((physicalMaps[P,σ].pointConvergesWithin_iff _ _ _).mp conv).1
  have hf : ∀ᶠ i in atTop, ∀ ρ ∈ Ioc (0 : ℝ) (1 / 2),
      -C ≤ -Real.log (k i (T i - ρ ^ 2)) - n / 2 * Real.log (4 * Real.pi * ρ ^ 2) := by
    filter_upwards [hσ.tendsto_atTop.eventually floor, agree] with i hi he
    have ht : ((X (some (σ i))).time : ℝ) = (xs i).time := by
      rw [← he]
      rfl
    have hp : (X (some (σ i))).point.val = (xs i).point.val := by
      rw [← he]
      rfl
    intro ρ hρ
    simpa only [kernelPotential, ht, hp, sub_sub_cancel, k, T, n] using hi ρ hρ (w i)
  have hsm := P.original_strict_past_actual_kernel_smooth_before_moving_pole
    full conc σ hσ K z xs ∅ conv
  have hv := hsm.1.tendsto_at (show (s,p) ∈
      {q : ℝ × K.lim.Carrier | q.1 ∈ interior K.lim.times ∧ q.1 < (z.time : ℝ)} from
        ⟨hs,before⟩)
  have hval : Tendsto (fun i => k i s) atTop
      (𝓝 ((P.originalOpenPairs none).flow.regularPartHeatKernel z
        (K.lim.toSpaceTime (p, ⟨s, interior_subset hs⟩)))) := by
    have heq : ∀ᶠ i in atTop,
        SmoothConvergence.pullFun (K.chart i) (K.toCarrier i) (fun q =>
          heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
            (P.ricciFlow (σ i)).locallySmooth (xs i).point.val (xs i).time
              q.point.val q.time) (s,p) = k i s := by
      filter_upwards [K.eventually_embedding] with i hi
      have ht := hi.1 (interior_subset hs)
      have hw : w i = (((K.chart i).slice ⟨s, ht⟩ (K.toCarrier i p))).val := by
        dsimp only [w]
        exact dite_eq_left ht
      simp only [SmoothConvergence.pullFun, k, dite_eq_left ht, hw,
        RegularChart.toSpaceTime_time, RegularChart.toSpaceTime_point]
    have hv' := hv.congr' heq
    simpa only [SmoothConvergence.pullFun, dite_eq_left (interior_subset hs), id_eq,
      Option.map_none] using hv'
  exact potential_floor_at_fixed_slice_of_uniform_source_ages k T hT before hgap hval hC
    (Nat.cast_nonneg _) hsmall hf

end RicciFlow.VolumeDichotomy.Closing
