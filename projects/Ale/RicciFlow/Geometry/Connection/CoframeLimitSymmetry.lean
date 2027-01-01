/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.FrameCoordinatesAction
import RicciFlow.Geometry.Manifold.OneFormLimit

/-! # The actual limiting coframe retains the original constant frame action

The coefficient action is explicitly the transpose of the frame's row matrix.
The proof uses the actual chart convergence of the same coframes, with no
smoothness or independently supplied symmetry of the limit.
-/

noncomputable section
open Bundle Filter Manifold
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Constant derivative action on the actual approximating metric frames gives
the exact transformation law for their same chartwise limiting coframe. -/
theorem coframe_limit_transformation_of_constant_frame_action
    (g : ℕ → SmoothRiemannianMetric I M)
    (X : ℕ → ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : ∀ n, IsLocalFrameOn I E ∞ (fun i x => X n i x) Set.univ)
    (horth : ∀ n x i j, (g n).inner x (X n i x) (X n j x) = if i = j then 1 else 0)
    (omegaL : ∀ x : M, TangentSpace I x →L[ℝ] EuclideanSpace ℝ ι)
    (hcharts : ∀ p, TendstoLocallyUniformlyOn (fun n => oneFormInExtChart
      (fun x => (metricFrameCoordinates (g n) (X n) (hframe n) (horth n) x
        ).toContinuousLinearMap) p) (oneFormInExtChart omegaL p) atTop (extChartAt I p).target)
    (f : M → M) (A : ι → ι → ℝ)
    (hact : ∀ n i x, mfderiv I I f x (X n i x) = ∑ j, A i j • X n j (f x)) :
    ∀ x, (omegaL (f x)).comp (mfderiv I I f x) =
      (Matrix.toEuclideanLin (Matrix.transpose A)).toContinuousLinearMap.comp (omegaL x) := by
  apply oneForm_transformation_of_tendsto
    (fun n x => (metricFrameCoordinates (g n) (X n) (hframe n) (horth n) x
      ).toContinuousLinearMap) omegaL
    (tendsto_oneForm_of_chartwise_limit _ omegaL hcharts) f
  intro n x
  exact metricFrameCoordinates_comp_of_frame_action (g n) (X n) (hframe n) (horth n)
    (mfderiv I I f x) A (fun i => hact n i x)

end DifferentialGeometry
