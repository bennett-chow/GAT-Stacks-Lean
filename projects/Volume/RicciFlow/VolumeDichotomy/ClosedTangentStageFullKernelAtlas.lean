/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentStagePrescribedPolePresentation
import RicciFlow.VolumeDichotomy.ClosedStableExactOriginalAtlasNativeProbabilities

/-! # A full-mass chart atlas for each original based tangent stage -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N] {L : ℝ}

/-- A single prescribed sequence of closed embeddings carries a stable smooth
atlas with full distinguished and all-pole kernel masses at every original
negative time. The set tested on the original stage is precisely the inverse
image of the slice ranges of those charts in the one-point extension. -/
theorem exists_full_kernel_atlas_on_original_tangent_stage
    (G : MetricFlow.{u} (Iic (0 : ℝ))) (z : G.Slice ⟨0, by simp⟩) (c : ℝ≥0) [NeZero c]
    (conc : G.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (dim : Module.finrank ℝ E = 4) (radius : BamlerCurvatureRadiusStatement E N)
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (closedTangentSourcePair G z c)) :
    let S := closedTangentSourcePair G z c
    ∃ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (full : R.times = Iic 0)
      (_ : R.HasSingletonSlice 0) (hc : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
      (e : AEIsometry S R) (domain : e.times = Iio 0)
      (A : (P.on_prescribed_pair_isometry e).StableExactOriginalProbabilityAtlas full hc),
      ∀ s : Iio (0 : ℝ),
        let a : e.times := ⟨s, domain.ge s.2⟩
        let source : S.times := ⟨s, e.subset_left a.2⟩
        let target : R.times := ⟨s, e.subset_right a.2⟩
        let image : Set (R.flow.Slice target) :=
          ⋃ j : {i // (s : ℝ) ∈ interior (A.charts i).lim.times},
            range ((A.charts j.val).lim.slice ⟨s, interior_subset j.property⟩)
        let covered := e.iso.slice a ⁻¹' image
        (S.conjugate.probability source : Measure (S.flow.Slice source)) covered = 1 ∧
          ∀ (t : e.times) (later : a < t) (x : S.flow.Slice ⟨t, e.subset_left t.2⟩),
            S.flow.kernel source ⟨t, e.subset_left t.2⟩ later.le x covered = 1 := by
  intro S
  obtain ⟨R, full, pole, hc, e, domain, _⟩ :=
    exists_filled_tangent_stage_on_prescribed_comparison G z c conc P
  let U := P.on_prescribed_pair_isometry e
  obtain ⟨A⟩ := U.exists_original_stable_exact_probability_atlas dim full pole hc radius
  refine ⟨R, full, pole, hc, e, domain, A, ?_⟩
  intro s a source target image covered
  have mass := A.masses s
  have embedding := (e.iso.slice a).toHomeomorph.measurableEmbedding
  constructor
  · exact (embedding.map_apply (S.conjugate.probability source) image).symm.trans
      ((congrArg (fun m : Measure (R.flow.Slice target) => m image) (e.map_probability a)).trans
        mass.1)
  · intro t later x
    have kernel := e.iso.map_kernel a t later.le x
    exact (embedding.map_apply (S.flow.kernel source _ later.le x) image).symm.trans
      ((congrArg (fun m : Measure (R.flow.Slice target) => m image) kernel).trans
        (mass.2 ⟨t, e.subset_right t.2⟩ later (e.iso.slice t x)))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
