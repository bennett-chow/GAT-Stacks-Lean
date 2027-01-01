/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularitySpatialAnchor
import RicciFlow.VolumeDichotomy.RegularityAnchoredL2
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! # Local spacetime L2 without an assumed coordinate anchor or moment -/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Separate continuity supplies its own bounded positive-volume anchor.
Consequently finite local gradient energy alone gives genuine spacetime L2
on a unit chart ball; the coordinate-square moment is a conclusion. -/
theorem spacetime_memLp_of_separate_continuity_gradient_energy
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (τ : Measure T) [IsFiniteMeasure τ]
    {d : ℕ} [NeZero d] (u : T → EuclideanSpace ℝ (Fin d) → ℝ)
    (ht : ∀ x, Continuous (fun t => u t x))
    (hs : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (u t))
    (henergy : (∫⁻ t, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ENNReal.ofReal (‖fderiv ℝ (u t) x‖ ^ 2) ∂volume ∂τ) < ⊤) :
    MemLp (Function.uncurry u) 2
      (τ.prod (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  obtain ⟨z, r, B, hr, hB, hsmall, hbound⟩ :=
    exists_uniformly_bounded_spatial_anchor isCompact_univ u
      (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one
      (fun x _ => (ht x).continuousOn) (fun t _ => (hs t).continuous.continuousOn)
  have hpos : 0 < volume (closedBall z r) :=
    (measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) z hr).trans_le
      (measure_mono ball_subset_closedBall)
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun x t => u t x) (fun t => (hs t).continuous) (fun x => (ht x).measurable)
  exact anchored_poincare_spacetime_memLp τ isClosed_closedBall.measurableSet hsmall hpos
    hB.le u hs (fun t x hx => hbound t (mem_univ _) x hx) (hm.comp measurable_swap) henergy

end RicciFlow.VolumeDichotomy
