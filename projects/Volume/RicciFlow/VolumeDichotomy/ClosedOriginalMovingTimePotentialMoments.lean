/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientMovingTimeKernelObservations
import RicciFlow.VolumeDichotomy.ClosedMovingPolePotentialProfiles

/-! # Two potential moments on the original space-time comparison maps -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

local notation "physicalRows[" P "," σ "]" =>
  (fun o : Option ℕ => ClosedNoncollapsedLimitPresentation.originalOpenPairs P (Option.map σ o))
local notation "physicalMaps[" P "," σ "]" =>
  Correspondence.reindex (ClosedNoncollapsedLimitPresentation.originalOpenComparison P)
    (Option.map σ)

/-- On every prescribed compact chart test the mean and second moment of the actual
closed-row potential converge together as the poles vary in space and time. -/
theorem original_strict_past_moving_pole_potential_moments
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (physicalRows[P,σ]) (physicalMaps[P,σ]) ∅)
    (θ : ℕ → ℕ) (hθ : StrictMono θ) (s : ℝ) (hs : s ∈ interior K.lim.times)
    (w : K.lim.Carrier)
    (c : RegularSliceComparison (K.lim.metric s) w (fun i => P.metric i s) (P.sliceKernel s)
      (fun B =>
        let τ : (physicalRows[P,σ] none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
        let μ : Measure ((physicalRows[P,σ] none).flow.Slice τ) :=
          (physicalRows[P,σ] none).conjugate.probability τ
        μ.real (K.lim.slice ⟨s, interior_subset hs⟩ '' B)))
    (hseq : c.seq = σ ∘ θ)
    (hem : ∀ i, ∃ hi : s ∈ (K.chart (θ i)).times, ∀ y : c.domain,
      c.embed i y = ((K.chart (θ i)).slice ⟨s, hi⟩ (K.toCarrier (θ i) y.val)).val)
    (x : (physicalRows[P,σ] none).flow.SpaceTime)
    (xs : ∀ i, (physicalRows[P,σ] (some i)).flow.SpaceTime) (J : Set ℝ)
    (hx : (physicalMaps[P,σ]).PointConvergesWithin
      (fun o => (SmoothConvergence.extend (P := physicalRows[P,σ]) x xs o).time)
      (fun o => (SmoothConvergence.extend (P := physicalRows[P,σ]) x xs o).point) J)
    (hst : s < (x.time : ℝ))
    (D : Set c.domain) (hD : IsCompact D) :
    let H (i : ℕ) : KernelFunction N := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let T (i : ℕ) : ℝ := (xs (θ i)).time
    let z (i : ℕ) : N := (xs (θ i)).point.val
    let pot (i : ℕ) : N → ℝ :=
      kernelPotential (P.metric (c.seq i)) (H (c.seq i)) s (T i) (z i)
    let ν (i : ℕ) : Measure N :=
      conjugateKernelMeasure (P.metric (c.seq i)) (H (c.seq i)) (T i) (z i) s
    let k (y : c.domain) := (physicalRows[P,σ] none).flow.regularPartHeatKernel x
      (K.lim.toSpaceTime (y.val, ⟨s, interior_subset hs⟩))
    let A := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * ((x.time : ℝ) - s))
    let m := regularChartOpenVolume K.lim s c.domain
    Tendsto (fun i => ∫ y in c.embed i '' D, pot i y ∂ν i) atTop
      (𝓝 (∫ y in D, Real.negMulLog (k y) - A * k y ∂m)) ∧
    Tendsto (fun i => ∫ y in c.embed i '' D, (pot i y) ^ 2 ∂ν i) atTop
      (𝓝 (∫ y in D, (-2 * (Real.sqrt (k y) * Real.log (Real.sqrt (k y))) -
        A * Real.sqrt (k y)) ^ 2 ∂m)) := by
  intro H T z pot ν k A m
  have profiles := closedKernel_first_and_second_potential_profiles (Module.finrank ℝ E) s
  have obs := P.original_strict_past_kernel_observations_on_prescribed_comparison full hH σ hσ K
    θ hθ s hs w c hseq hem x xs J hx hst
  exact ⟨obs _ _ (fun y => (profiles.1 _ hst y).1) (fun t _ => (profiles.2.1 t).1)
      (fun t _ y hy => (profiles.2.2 t y hy).1) D hD,
    obs _ _ (fun y => (profiles.1 _ hst y).2) (fun t _ => (profiles.2.1 t).2)
      (fun t _ y hy => (profiles.2.2 t y hy).2) D hD⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
