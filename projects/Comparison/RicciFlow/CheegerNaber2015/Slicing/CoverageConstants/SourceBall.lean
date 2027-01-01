/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Topology.SigmaCompactOpen
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.OriginalBall
import RicciFlow.CheegerNaber2015.Slicing.RadialImage

/-! The small source ball has controlled target oscillation and a measurable unit-ball image. -/

noncomputable section

open Bundle Manifold Set MeasureTheory Metric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure

/-- Conversion of the componentwise radius bound to the Euclidean target norm. -/
def slicingMapOscillationConstant (k : ℕ) : ℝ :=
  2 * max 1 ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap‖

theorem one_le_slicingMapOscillationConstant (k : ℕ) : 1 ≤ slicingMapOscillationConstant k := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap
  change 1 ≤ 2 * max 1 ‖L‖
  linarith [le_max_left 1 ‖L‖]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
/-- The Euclidean image of the unit ball is Borel, as a countable union
of compact sets in the target. The tuple only needs to be smooth on its original ball. -/
theorem IsComponentSplittingOnBall.measurableSet_image_unitBall {g : SmoothRiemannianMetric I M}
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ : ℝ} (hu : IsComponentSplittingOnBall g u p 2 δ) :
    MeasurableSet (euclideanTuple u '' riemannianBallOf g p 1) := by
  have hU : IsOpen (riemannianBallOf g p 1) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hc := (HorizontalLift.contMDiffOn_euclideanTuple hu.smooth).continuousOn.mono
    (riemannianBallOf_mono g p (by norm_num : (1 : ℝ) ≤ 2))
  obtain ⟨K, hk, he⟩ := (Geometry.isSigmaCompact_of_isOpen I hU).image_of_continuousOn hc
  rw [← he]
  exact MeasurableSet.iUnion fun i => (hk i).isClosed.measurableSet

variable [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] [ConnectedSpace M]

/-- Initial points in the small source ball start within O(k)τ of the
center value, with a constant independent of the manifold and map. -/
theorem IsComponentSplittingOnBall.norm_euclideanTuple_sub_center_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p : M} {δ : ℝ}
    (hu : IsComponentSplittingOnBall g u p 2 δ) (hg : RiemannianMetricComplete g) (hδ : δ ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) {z : M} (hz : z ∈ riemannianBallOf g p τ) :
    ‖euclideanTuple u z - euclideanTuple u p‖ ≤ slicingMapOscillationConstant k * τ := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap
  let y := fun a : Fin k => u a z - u a p
  have hsub := riemannianBallOf_mono g p (hτ1.trans (by norm_num : (1 : ℝ) ≤ 2))
  have hc (a : Fin k) : |u a z - u a p| ≤ τ * 2 := by
    exact abs_sub_le_radius_mul_of_gradient_bound g hg p hτ (by norm_num)
      (((hu.smooth a).mono hsub).of_le (by simp))
      (fun x hx => (hu.gradient a x (hsub hx)).trans (by linarith)) hz
  have hy : ‖y‖ ≤ τ * 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => hc a
  have he : euclideanTuple u z - euclideanTuple u p = T y := by
    rw [show y = (fun a => u a z) - (fun a => u a p) from rfl, map_sub]
    rfl
  rw [he]
  calc
    _ ≤ ‖T‖ * ‖y‖ := T.le_opNorm _
    _ ≤ max 1 ‖T‖ * (τ * 2) := mul_le_mul (le_max_right _ _) hy (norm_nonneg _)
      (le_max_left 1 _ |>.trans' zero_le_one)
    _ = _ := by unfold slicingMapOscillationConstant; dsimp [T]; ring

end DifferentialGeometry
