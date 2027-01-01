/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.RegularPart
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryDeletedSet

/-! # The literal native regular locus on the same fixed metric-model slice -/

noncomputable section
open Set Metric Bamler Bamler.MetricFlow
namespace RicciFlow.VolumeDichotomy.Closing

/-- At a genuine left-accumulation time the native regular locus pulls back to
an open set of the chosen metric model. The model map is the supplied actual
slice map, without replacing the ambient point or the time. -/
theorem native_regular_slice_preimage_isOpen
    {I : Set ℝ} (F : MetricFlow I) (t : I) (ht : IsLeftAccumulationTime I t)
    {M : Type*} [TopologicalSpace M] {j : M → F.Slice t} (continuous : Continuous j) :
    IsOpen {x | (⟨t, j x⟩ : F.SpaceTime) ∈ F.regularPart} :=
  F.isOpen_regularPart.preimage ((F.continuous_sliceInclusion t ht).comp continuous)

/-- The closed clipped coordinate set removes exactly the actual native
nonregular points in the smaller inverse-chart ball. No identification with a
larger metric-singular set or with a spacetime codimension bound is used. -/
theorem clipped_native_regular_deleted_set
    {I : Set ℝ} (F : MetricFlow I) (t : I) (ht : IsLeftAccumulationTime I t)
    {M V : Type*} [TopologicalSpace M] [PseudoMetricSpace V]
    {j : M → F.Slice t} (continuous : Continuous j)
    {O : Set V} (op : IsOpen O) {ψ : V → M} (chart : ContinuousOn ψ O)
    {c : V} {r Ri : ℝ} (inside : ball c r ⊆ O) (nested : r ≤ Ri) :
    let R := {x | (⟨t, j x⟩ : F.SpaceTime) ∈ F.regularPart}
    let S := closedBall c Ri \ (O ∩ ψ ⁻¹' R)
    IsClosed S ∧ ball c r \ S =
      {y ∈ ball c r | (⟨t, j (ψ y)⟩ : F.SpaceTime) ∈ F.regularPart} := by
  intro R S
  have regular := native_regular_slice_preimage_isOpen F t ht continuous
  refine ⟨clipped_inverse_chart_deleted_set_closed op chart regular c Ri, ?_⟩
  exact regular_ball_sdiff_inverse_chart_deleted_set inside nested

end RicciFlow.VolumeDichotomy.Closing
