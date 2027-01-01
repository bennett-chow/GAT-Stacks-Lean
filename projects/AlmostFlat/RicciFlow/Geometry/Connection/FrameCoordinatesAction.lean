/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.FrameCoordinates

/-! # The actual coefficient action of a map on a full metric frame

A row convention for the frame action becomes the transpose matrix on coframe
values. The identity follows from the full-frame expansion; an isometry or
connection assumption is not needed for it.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- A specified row action on the actual full frame gives the exact coframe
coefficient law. The same actual fiber map appears on the left. -/
theorem metricFrameCoordinates_apply_of_frame_action
    {x y : M} (F : TangentSpace I x →L[ℝ] TangentSpace I y) (A : ι → ι → ℝ)
    (hF : ∀ i, F (X i x) = ∑ j, A i j • X j y) (v : TangentSpace I x) (j : ι) :
    metricFrameCoordinates g X hframe horth y (F v) j =
      ∑ i, A i j * metricFrameCoordinates g X hframe horth x v i := by
  have hv : ∑ i, g.inner x v (X i x) • X i x = v :=
    sum_inner_smul_eq g X hframe horth x v
  calc
    _ = g.inner y (F (∑ i, g.inner x v (X i x) • X i x)) (X j y) := by
      rw [hv, metricFrameCoordinates_apply]
    _ = _ := by
      simp only [map_sum, map_smul, hF, metricFrameCoordinates_apply]
      simp [horth, mul_comm]

/-- In matrix form the coframe transforms by the transpose of the frame's
row-action matrix. No unspecified change of coefficient coordinates is used. -/
theorem metricFrameCoordinates_comp_of_frame_action
    {x y : M} (F : TangentSpace I x →L[ℝ] TangentSpace I y) (A : ι → ι → ℝ)
    (hF : ∀ i, F (X i x) = ∑ j, A i j • X j y) :
    (metricFrameCoordinates g X hframe horth y).toContinuousLinearMap.comp F =
      (Matrix.toEuclideanLin (Matrix.transpose A)).toContinuousLinearMap.comp
        (metricFrameCoordinates g X hframe horth x).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro j
  change metricFrameCoordinates g X hframe horth y (F v) j = _
  rw [metricFrameCoordinates_apply_of_frame_action g X hframe horth F A hF]
  rfl

end DifferentialGeometry
