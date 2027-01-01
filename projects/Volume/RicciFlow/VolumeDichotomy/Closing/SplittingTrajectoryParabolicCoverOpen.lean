/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSlice

/-! # Genuine open chart pieces from an actual P-star cover

Slice-wise P-star openness and the actual continuous chart slice map produce
the open pieces used in finite-volume transfer. Time faces are retained;
no time-interior, completeness or full regular-row-mass premise is added.
-/
noncomputable section
open Set DifferentialGeometry
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u v

/-- Pull the original geometric P-star cover back to open chart regions within
one prescribed open smooth-locus neighborhood. The covered set need not be open. -/
theorem splittingTrajectory_parabolic_cover_open_refinement
    {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart) (t : φ.times)
    {ι : Type v} (q : ι → F.SpaceTime) (r : ℝ≥0)
    (hb : ∀ j, ((q j).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I)
    (U B : Set φ.Carrier) (hB : IsOpen B) (hUB : U ⊆ B)
    (hcover : ∀ x ∈ U, ∃ j, φ.toSpaceTime (x, t) ∈
      F.parabolicNeighborhood (q j) r (r ^ 2) (r ^ 2) (hb j)) :
    ∃ W : ι → Set φ.Carrier, (∀ j, IsOpen (W j)) ∧ U ⊆ ⋃ j, W j ∧
      (∀ j, W j ⊆ B) ∧ ∀ j, ∀ x ∈ W j, φ.toSpaceTime (x, t) ∈
        F.parabolicNeighborhood (q j) r (r ^ 2) (r ^ 2) (hb j) := by
  let s : I := ⟨t, φ.times_subset t.2⟩
  let V (j : ι) : Set (F.Slice s) := {y |
    (⟨s, y⟩ : F.SpaceTime) ∈ F.parabolicNeighborhood (q j) r (r ^ 2) (r ^ 2) (hb j)}
  let W (j : ι) := B ∩ (φ.slice t) ⁻¹' V j
  have hV (j : ι) : IsOpen (V j) :=
    F.isOpen_parabolicNeighborhood_slice (q j) r (r ^ 2) (r ^ 2) (hb j) s
  refine ⟨W, fun j => hB.inter ((hV j).preimage (φ.continuous_slice_of_lipschitz t)),
    ?_, fun _ => inter_subset_left, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨j, hUB hx, hj⟩
  · intro j x hx
    exact hx.2

end RicciFlow.VolumeDichotomy.Closing
