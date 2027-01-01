/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoop
import Mathlib.Analysis.Calculus.MeanValue

/-! # Local metric isometry and coordinate control of actual short-loop deck maps

The identity `F ∘ D = F` implies exact preservation of the actual pullback
metric. Quadratic metric comparison then controls the actual coordinate
differential and its displacement on the full permitted convex ball.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
  {R : ℝ}
  (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
    (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
  (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
  (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
    G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)

include hmetric in
/-- An actual short-loop deck map preserves the intrinsic pullback metric
on its allowed domain. This follows from its projection identity, rather
than being an extra isometry assumption. -/
theorem intrinsicShortLoopDeck_metric
    (a : IntrinsicShortLoop g hEnorm p R) {x : E} (hx : ‖(a : E)‖ + ‖x‖ < R)
    (v w : E) :
    G.inner (intrinsicShortLoopDeck g hEnorm p hloc a x)
      (fderiv ℝ (intrinsicShortLoopDeck g hEnorm p hloc a) x v)
      (fderiv ℝ (intrinsicShortLoopDeck g hEnorm p hloc a) x w) = G.inner x v w := by
  change ∀ q : M, ∀ z : TangentSpace I q,
    ‖z‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner q z z)) at hEnorm
  let D := intrinsicShortLoopDeck g hEnorm p hloc a
  let F := intrinsicFramedExp g hEnorm p
  have hxb : x ∈ Metric.ball (0 : E) (R - ‖(a : E)‖) := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hxR : x ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg (a : E)]
  have hDxR : D x ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    exact (intrinsicShortLoopDeck_norm_le g hEnorm p hloc a hx).trans_lt hx
  have hD : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) D x :=
    ((intrinsicShortLoopDeck_isLocalDiffeomorphOn g hEnorm p hloc a)
      ⟨x, hxb⟩).mdifferentiableAt (by simp)
  have hproj : F ∘ D =ᶠ[𝓝 x] F := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxb] with y hy
    exact intrinsicShortLoopDeck_proj g hEnorm p hloc a (by
      have hy' : ‖y‖ < R - ‖(a : E)‖ := by
        simpa only [Metric.mem_ball, dist_zero_right] using hy
      linarith)
  have hpoint : F (D x) = F x := hproj.eq_of_nhds
  have hdiff (z : E) :
      (show E from mfderiv 𝓘(ℝ, E) I F (D x) (fderiv ℝ D x z)) =
        mfderiv 𝓘(ℝ, E) I F x z := by
    have hF : MDifferentiableAt 𝓘(ℝ, E) I F (D x) :=
      (intrinsicFrame_smooth g hEnorm p).mdifferentiable (by simp) _
    have hc := mfderiv_comp_apply x hF hD z
    rw [hproj.mfderiv_eq, mfderiv_eq_fderiv] at hc
    exact hc.symm
  change G.inner (D x) (fderiv ℝ D x v) (fderiv ℝ D x w) = G.inner x v w
  rw [hmetric _ hDxR, hmetric _ hxR, intrinsicFrameMetric_apply, intrinsicFrameMetric_apply]
  change g.inner (F (D x)) (show E from mfderiv 𝓘(ℝ, E) I F (D x) (fderiv ℝ D x v))
      (show E from mfderiv 𝓘(ℝ, E) I F (D x) (fderiv ℝ D x w)) =
    g.inner (F x) (mfderiv 𝓘(ℝ, E) I F x v) (mfderiv 𝓘(ℝ, E) I F x w)
  rw [hdiff, hdiff, hpoint]

variable (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
  (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2)

include hmetric hcomp in
/-- The actual deck differential has coordinate operator norm at most two
under the standard one-half/two pullback metric comparison. -/
theorem norm_fderiv_intrinsicShortLoopDeck_le_two
    (a : IntrinsicShortLoop g hEnorm p R) {x : E} (hx : ‖(a : E)‖ + ‖x‖ < R) :
    ‖fderiv ℝ (intrinsicShortLoopDeck g hEnorm p hloc a) x‖ ≤ 2 := by
  have hxR : x ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg (a : E)]
  have hDxR : intrinsicShortLoopDeck g hEnorm p hloc a x ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    exact (intrinsicShortLoopDeck_norm_le g hEnorm p hloc a hx).trans_lt hx
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hm := (hcomp _ hDxR (fderiv ℝ (intrinsicShortLoopDeck g hEnorm p hloc a) x v)).1
  rw [intrinsicShortLoopDeck_metric g hEnorm p hloc G hmetric a hx] at hm
  have hb := hm.trans (hcomp x hxR v).2
  nlinarith [norm_nonneg v,
    norm_nonneg (fderiv ℝ (intrinsicShortLoopDeck g hEnorm p hloc a) x v)]

include hmetric hcomp in
/-- The actual deck map is two-Lipschitz in source coordinates on its full
allowed convex ball. This is an upper bound, not global injectivity. -/
theorem lipschitzOnWith_intrinsicShortLoopDeck
    (a : IntrinsicShortLoop g hEnorm p R) :
    LipschitzOnWith 2 (intrinsicShortLoopDeck g hEnorm p hloc a)
      (Metric.ball (0 : E) (R - ‖(a : E)‖)) := by
  apply (convex_ball (0 : E) (R - ‖(a : E)‖)).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro x hx
    exact (((intrinsicShortLoopDeck_isLocalDiffeomorphOn g hEnorm p hloc a)
      ⟨x, hx⟩).mdifferentiableAt (by simp)).differentiableAt
  · intro x hx
    change ‖fderiv ℝ (intrinsicShortLoopDeck g hEnorm p hloc a) x‖ ≤ (2 : ℝ)
    apply norm_fderiv_intrinsicShortLoopDeck_le_two g hEnorm p hloc G hmetric hcomp a
    have hx' : ‖x‖ < R - ‖(a : E)‖ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    linarith

include hmetric hcomp in
/-- Coordinate displacement from the actual loop endpoint is controlled by
twice the launch displacement from zero. -/
theorem norm_intrinsicShortLoopDeck_sub_loop_le
    (a : IntrinsicShortLoop g hEnorm p R) {x : E} (hx : ‖(a : E)‖ + ‖x‖ < R) :
    ‖intrinsicShortLoopDeck g hEnorm p hloc a x - (a : E)‖ ≤ 2 * ‖x‖ := by
  have hzero : (0 : E) ∈ Metric.ball (0 : E) (R - ‖(a : E)‖) :=
    Metric.mem_ball_self (sub_pos.mpr a.property.1)
  have hxb : x ∈ Metric.ball (0 : E) (R - ‖(a : E)‖) := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hLip := lipschitzOnWith_intrinsicShortLoopDeck g hEnorm p hloc G hmetric hcomp a
  have h := hLip.dist_le_mul x hxb 0 hzero
  simpa only [intrinsicShortLoopDeck_zero, dist_eq_norm, sub_zero, NNReal.coe_ofNat] using h

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
