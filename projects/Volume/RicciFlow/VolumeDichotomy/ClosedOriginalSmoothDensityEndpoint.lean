/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSmoothFromActualEntropy
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange
import RicciFlow.VolumeDichotomy.ClosedRegularSliceDensityLawEndpoint

/-! # Regularity of limiting poles on a fixed physical slice

A sequence may approach its endpoint in the ambient slice distance. Equality
of the earlier density laws along the sequence passes the entropy threshold
at the reference pole to that endpoint on the very same closed rows.
-/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open RicciFlow.Analysis.Heat.SmoothKernel Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) :
    MeasurableSpace V := borel V

/-- One tolerance works for every reference pole, earlier age and convergent
sequence of poles. Their common density law fixes the potential mean, even
before smoothness of the endpoint has been established. -/
theorem exists_original_smooth_locus_threshold_at_density_law_endpoint
    (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
      (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
      (full : Q.times = Iic h) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
      (_ : Q.HasSingletonSlice h) (σ : ℕ → ℕ), StrictMono σ → ∀ {ι : Type*}
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (s t : (P.originalOpenPairs none).times) (before : s < t),
      let F := (P.originalOpenPairs none).flow
      let n := Module.finrank ℝ E
      let V := P.originalAtlasSliceDomain σ K s n
      let e := SliceManifold.toSlice (F := F) (n := n) s.2 ∘ (Subtype.val : V → _)
      let μ (z : F.Slice t) := F.kernel s t before.le z
      let k (z : F.Slice t) (x : F.Slice s) := F.regularPartHeatKernel ⟨t,z⟩ ⟨s,x⟩
      let A := (n : ℝ)/2 * Real.log (4 * Real.pi * ((t : ℝ) - s.val))
      ∀ (q p : F.Slice t) (ps : ℕ → F.Slice t), Tendsto ps atTop (𝓝 p) →
        μ q (range e) = 1 → μ p (range e) = 1 →
        (∀ j, ((μ (ps j)).comap e).map (k (ps j) ∘ e) = ((μ q).comap e).map (k q ∘ e)) →
        -ε/2 ≤ (∫ y, -Real.log (k q y) - A ∂μ q) - (n : ℝ)/2 →
        (⟨t,p⟩ : F.SpaceTime) ∈ P.originalSelectedSmoothLocus full conc σ := by
  obtain ⟨ε,positive,regular⟩ := exists_original_smooth_locus_threshold_of_actual_potential_mean E N
  refine ⟨ε,positive,?_⟩
  intro h L hh Q P full conc pole σ hσ ι K s t before F n V e μ k A q p ps cv mq mp law threshold
  have ord := (P.original_strict_past_setting full conc).ordConnected_times none
  have nontrivial := P.originalOpenPairs_nontrivial full none
  have times : (P.originalOpenPairs none).times = Iio h := P.originalOpenPairs_times full none
  have earlier (a : ℝ) (ha : a ∈ (P.originalOpenPairs none).times) :
      ∃ b ∈ (P.originalOpenPairs none).times, b < a :=
    ⟨a-1,times.ge ((sub_lt_self a one_pos).trans (times.le ha)), sub_lt_self a one_pos⟩
  have accum : IsLeftAccumulationTime (P.originalOpenPairs none).times t :=
    isLeftAccumulationTime_of_Ioo_subset (a := (t : ℝ)-1) (by linarith)
      (fun b hb => times.ge (hb.2.trans (times.le t.2)))
  let : SigmaCompactSpace (SliceManifold F s n) := SliceManifold.sigmaCompactSpace ord nontrivial
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 n) V.isOpen)
  let Z (y : F.Slice t) : F.SpaceTime := ⟨t,y⟩
  let Kd (z : F.Slice t) (x : V) := F.regularPartHeatKernel (Z z) (x.val : F.regularPart)
  have eqn (z : F.Slice t) : k z ∘ e = Kd z :=
    funext fun x => congrArg (F.regularPartHeatKernel (Z z)) (SliceManifold.mk_toSlice s.2 x.val)
  have density := closedRegularSlice_density_law_closed_at_endpoint (F := F)
    ord nontrivial earlier s
    (Nat.pos_of_ne_zero (NeZero.ne n)) V (Z q) (Z p) before before (Z ∘ ps) (fun _ => before)
    ((F.continuous_sliceInclusion t accum).continuousAt.tendsto.comp cv) mp
    (fun j => by
      change ((μ (ps j)).comap e).map (Kd (ps j)) = ((μ q).comap e).map (Kd q)
      rw [← eqn,← eqn]
      exact law j)
  have means := (closedRegularSlice_potential_means_of_full_mass_density_law ord nontrivial earlier
    s (Z p) (Z q) before before n V A mp mq (by
      change ((μ p).comap e).map (k p ∘ e) = ((μ q).comap e).map (k q ∘ e)
      rw [eqn,eqn]
      exact density)).2
  apply regular P full conc pole σ hσ K s (Z p) before
  · exact (P.original_atlas_slice_range σ K s rfl) ▸ mp
  · exact threshold.trans_eq (congrArg (fun a : ℝ => a - (n : ℝ)/2) means.symm)

end RicciFlow.VolumeDichotomy
