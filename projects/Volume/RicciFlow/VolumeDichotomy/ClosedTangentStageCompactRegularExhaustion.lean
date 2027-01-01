/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentStagePrescribedPolePresentation
import RicciFlow.VolumeDichotomy.ClosedOriginalNativeCompactExhaustion
import RicciFlow.VolumeDichotomy.ClosedRegularChartEntropyFromClosedRadii
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius
import RicciFlow.VolumeDichotomy.FlowIsometryRegularity
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction

/-! # Compact exhaustion of the regular slices at each prescribed tangent scale -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf

/-- Filling the terminal pole preserves spacetime regularity and its precise
dimension at each strictly negative time, even at individual exceptional points. -/
theorem tangent_stage_pole_extension_preserves_local_dimension
    {S R : MetricFlowPair.{u} (Iic (0 : ℝ))} (e : AEIsometry S R)
    (domain : e.times = Iio (0 : ℝ)) (t : e.times)
    (x : S.flow.Slice ⟨t, e.subset_left t.2⟩) (d : ℕ) :
    S.flow.HasLocalDimension ⟨⟨t, e.subset_left t.2⟩, x⟩ d ↔
      R.flow.HasLocalDimension ⟨⟨t, e.subset_right t.2⟩, e.iso.slice t x⟩ d := by
  have ord : e.times.OrdConnected := domain.symm ▸ ordConnected_Iio
  have op : IsOpen e.times := domain.symm ▸ isOpen_Iio
  have acc : ∀ a ∈ e.times, IsLeftAccumulationTime e.times a :=
    fun _ ha => isLeftAccumulationTime_of_isOpen op ha
  let w : (S.flow.restrict e.subset_left).SpaceTime := ⟨t, x⟩
  let v := flowIsometrySpaceTime e.iso w
  exact (hasLocalDimension_restrict_iff (F := S.flow) e.subset_left ord
    (op.preimage continuous_subtype_val) (fun s => acc s s.2) w d).symm.trans
    ((flowIsometry_hasLocalDimension_iff e.iso acc w d).trans
      (hasLocalDimension_restrict_iff (F := R.flow) e.subset_right ord
        (op.preimage continuous_subtype_val) (fun s => acc s s.2) v d))

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] {L : ℝ}

/-- One sequence at this based tangent scale exhausts every compact set of its
native regular slice manifold. The source metrics, poles and embeddings are the
original ones. The target mass is evaluated on the original strict-past kernel
through the very isometry used to extend the comparison to a singleton pole. -/
theorem exists_regular_compact_exhaustion_on_prescribed_tangent_stage
    (G : MetricFlow.{u} (Iic (0 : ℝ))) (z : G.Slice ⟨0, by simp⟩) (c : ℝ≥0) [NeZero c]
    (conc : G.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) (dim : Module.finrank ℝ E = 4)
    (radius : BamlerCurvatureRadiusStatement E N)
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L
      (closedTangentSourcePair G z c)) :
    let S := closedTangentSourcePair G z c
    ∃ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (full : R.times = Iic 0)
      (_ : R.HasSingletonSlice 0) (hc : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
      (e : AEIsometry S R) (eq : e.times = Iio 0),
      let U := P.on_prescribed_pair_isometry e
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ t : (U.originalOpenPairs none).times,
        let F := (U.originalOpenPairs none).flow
        let d := Module.finrank ℝ E
        let M := SliceManifold F t d
        letI : SigmaCompactSpace M := SliceManifold.sigmaCompactSpace
          ((U.original_strict_past_setting full hc).ordConnected_times none)
          (U.originalOpenPairs_nontrivial full none)
        let a : e.times := ⟨t, eq.ge t.2.1⟩
        let mass := (S.conjugate.probability ⟨t, e.subset_left a.2⟩).toMeasure
        ∀ (x : M) (K : Set M), IsCompact K →
          ∃ B : RegularSliceComparison (SliceManifold.metric F t d) x (fun n => P.metric n t)
            (P.sliceKernel t)
            (fun A => mass.real (e.iso.slice a ⁻¹' (SliceManifold.toSlice t.2 '' A))),
            K ⊆ B.domain ∧ ∃ o, B.seq = fun i => σ (i + o) := by
  intro S
  obtain ⟨R, full, singleton, hc, e, eq, _⟩ :=
    exists_filled_tangent_stage_on_prescribed_comparison G z c conc P
  let U := P.on_prescribed_pair_isometry e
  let one := radius.toUnitSplitStatic
  let three := radius.toClosedPastThreeSplitUnitRegularity
  obtain ⟨σ, mono, atlas⟩ := U.original_native_compact_exhaustion_of_regular_chart_entropy dim
    full singleton (dim ▸ hc) one three (closedRegularChartEntropyReference_of_closed_radii E N
      one three)
  refine ⟨R, full, singleton, hc, e, eq, σ, mono, ?_⟩
  intro t F d M
  dsimp only
  let a : e.times := ⟨t, eq.ge t.2.1⟩
  let mass := (S.conjugate.probability ⟨t, e.subset_left a.2⟩).toMeasure
  have equal (A : Set M) :
      ((U.originalOpenPairs none).conjugate.probability t).toMeasure.real
        (SliceManifold.toSlice (F := F) t.2 '' A) =
      mass.real (e.iso.slice a ⁻¹' (SliceManifold.toSlice (F := F) t.2 '' A)) := by
    apply congrArg ENNReal.toReal
    exact (congrArg (fun m : Measure (R.flow.Slice ⟨t, e.subset_right a.2⟩) =>
      m (SliceManifold.toSlice (F := F) t.2 '' A)) (e.map_probability a).symm).trans
        ((e.iso.slice a).toHomeomorph.measurableEmbedding.map_apply mass _)
  have hm := funext equal
  intro x K compact
  obtain ⟨chart, inside, rows⟩ := atlas t x K compact
  rw [← hm]
  exact ⟨chart, inside, rows⟩

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
