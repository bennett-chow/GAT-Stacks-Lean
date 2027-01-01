/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.BilinearCoordinatesAction
import RicciFlow.Geometry.Connection.CoframeLimitSymmetry
import RicciFlow.Geometry.Connection.FrameCoordinatesIsometry
import RicciFlow.Analysis.Normed.Operator.BilinearLimit
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # The same actual orthogonal action on the limiting bracket and coframe

The actual finite-stage metric isometry and constant frame action construct
one fixed orthogonal coefficient operator. Actual negative torsion-mean
convergence and actual chart coframe convergence make that same operator
preserve the limiting bracket and transform the limiting coframe. No symmetry
or smoothness of the limit is assumed separately.
-/

noncomputable section
open Bundle Filter Manifold
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry
open Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A genuine constant frame symmetry gives one orthogonal operator acting
on both the same limiting negative torsion mean and the same limiting coframe. -/
theorem exists_isometry_action_on_lie_coframe_limit
    (g : ℕ → SmoothRiemannianMetric I M)
    (X : ℕ → ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : ∀ n, IsLocalFrameOn I E ∞ (fun i x => X n i x) Set.univ)
    (horth : ∀ n x i j, (g n).inner x (X n i x) (X n j x) = if i = j then 1 else 0)
    (b : M) (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hB : Tendsto (fun n => -metricFrameBilinearCoordinates (g n) (X n) (hframe n) (horth n) b
      (frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
        (frameTorsionForm (g n) (X n)) b)) atTop (𝓝 B))
    (omegaL : ∀ x : M, TangentSpace I x →L[ℝ] EuclideanSpace ℝ ι)
    (hcharts : ∀ p, TendstoLocallyUniformlyOn (fun n => oneFormInExtChart
      (fun x => (metricFrameCoordinates (g n) (X n) (hframe n) (horth n) x
        ).toContinuousLinearMap) p) (oneFormInExtChart omegaL p) atTop (extChartAt I p).target)
    (Φ : M ≃ₘ⟮I, I⟯ M) (A : ι → ι → ℝ)
    (hmetric : ∀ n x v w, (g n).inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) =
      (g n).inner x v w)
    (hAX : ∀ n i x, mfderiv I I Φ x (X n i x) = ∑ j, A i j • X n j (Φ x)) :
    ∃ L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
      L.toContinuousLinearEquiv.toContinuousLinearMap =
        (Matrix.toEuclideanLin (Matrix.transpose A)).toContinuousLinearMap ∧
      (∀ u v, L (B u v) = B (L u) (L v)) ∧
      ∀ x, (omegaL (Φ x)).comp (mfderiv I I Φ x) =
        L.toContinuousLinearEquiv.toContinuousLinearMap.comp (omegaL x) := by
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_frame_action
    (g 0) (X 0) (hframe 0) (horth 0) (Φ.mfderivToContinuousLinearEquiv (by simp) b)
    (fun v => hmetric 0 b v v) A (fun i => hAX 0 i b)
  let F := (Matrix.toEuclideanLin (Matrix.transpose A)).toContinuousLinearMap
  have hact (n : ℕ) (u v : EuclideanSpace ℝ ι) :
      F ((-metricFrameBilinearCoordinates (g n) (X n) (hframe n) (horth n) b
        (frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
          (frameTorsionForm (g n) (X n)) b)) u v) =
      (-metricFrameBilinearCoordinates (g n) (X n) (hframe n) (horth n) b
        (frameTensorMeanProjection (g n) (X n) (hframe n) (horth n)
          (frameTorsionForm (g n) (X n)) b)) (F u) (F v) := by
    simp only [_root_.neg_apply, map_neg]
    exact congrArg Neg.neg (metricFrameBilinearCoordinates_mean_transformation
      (g n) (X n) (hframe n) (horth n) Φ (hmetric n) A (hAX n) b u v)
  have hfinal := ContinuousLinearMap.bilinear_equivariance_of_tendsto _ B hB F hact
  refine ⟨L, hL, ?_, ?_⟩
  · intro u v
    change L.toContinuousLinearEquiv.toContinuousLinearMap (B u v) =
      B (L.toContinuousLinearEquiv.toContinuousLinearMap u)
        (L.toContinuousLinearEquiv.toContinuousLinearMap v)
    rw [hL]
    exact hfinal u v
  · intro x
    rw [hL]
    exact coframe_limit_transformation_of_constant_frame_action g X hframe horth
      omegaL hcharts Φ A hAX x

end DifferentialGeometry
