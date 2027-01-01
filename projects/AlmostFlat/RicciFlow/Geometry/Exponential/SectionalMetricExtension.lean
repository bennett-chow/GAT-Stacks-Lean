/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.SectionalRadius
import RicciFlow.Geometry.Curvature.Bounds.LocalPullback
import DifferentialGeometry.Geometry.Metric.Construction.CompleteExtension
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.IntrinsicSmoothness

/-! # A complete extension on the dimensional exponential scale

The intrinsic framed exponential is only required to be a local diffeomorphism.
Its metric on half the controlled ball extends to a complete smooth metric on
the model vector space, retaining the original sectional bound on that ball.
This supplies an actual global metric for the radial-frame construction.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Curvature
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

/-- Complete extension of the actual exponential pullback metric, retaining
metric comparison and sectional pinching on a dimensionally chosen ball. -/
theorem exists_complete_intrinsic_frame_metric_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M) :
    let r := (sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K) / 2
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E,
      RiemannianMetricComplete G ∧
      (∀ z : E, ‖z‖ ≤ r → ∀ v w : E,
        G.inner z v w = intrinsicFrameMetric (I := I) g hEnorm p z v w) ∧
      (∀ z : E, ‖z‖ ≤ r → ∀ v : E,
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner z v v ∧ G.inner z v v ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ z ∈ Metric.ball (0 : E) r, ∀ v w : TangentSpace 𝓘(ℝ, E) z,
        LinearIndependent ℝ ![v, w] → |sectionalCurvature G z v w| ≤ K) ∧
      ∀ v w : E, G.inner 0 v w = inner ℝ v w := by
  change ∀ x : M, ∀ v : TangentSpace I x,
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) at hEnorm
  let R := sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K
  have hR : 0 < R := div_pos (sectionalControlRadius_pos _) (Real.sqrt_pos.mpr hK)
  obtain ⟨hb, hl⟩ := intrinsicFrame_control_of_sectional_bound g hEnorm hK hsec p
  have hpos (z : E) (hz : z ∈ Metric.ball (0 : E) R) (v : E) (hv : v ≠ 0) :
      0 < intrinsicFrameMetric (I := I) g hEnorm p z v v :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))).trans_le
      (hb z hz v).1
  obtain ⟨G, hcomplete, _, heq⟩ :=
    Geometry.exists_complete_metric_extension_of_contDiffOn_bilinearField_on_ball
      (intrinsicFrameMetric (I := I) g hEnorm p)
      (show 0 < R / 2 by positivity) (show R / 2 < R by linarith)
      (fun z _ v w => by simp only [intrinsicFrameMetric_apply]; exact g.symm _ _ _)
      hpos (contDiff_intrinsicFrameMetric g hEnorm p).contDiffOn
  have hsub (z : E) (hz : ‖z‖ ≤ R / 2) : z ∈ Metric.ball (0 : E) R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hz.trans_lt (by linarith : R / 2 < R)
  refine ⟨G, hcomplete, heq, ?_, ?_, ?_⟩
  · intro z hz v
    rw [heq z hz]
    exact hb z (hsub z hz) v
  · intro z hz v w hvw
    have hl' : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p) (Metric.ball (0 : E) (R / 2)) :=
      fun y => hl ⟨y, hsub y (by
        have hy : ‖(y : E)‖ < R / 2 := by
          simpa only [Metric.mem_ball, dist_zero_right] using y.property
        exact hy.le)⟩
    apply abs_sectionalCurvature_le_of_local_pullback G g
      (intrinsicFramedExp (I := I) g hEnorm p) Metric.isOpen_ball hl' ?_ hz
      (hsec _) v w hvw
    intro y hy a b
    have hy' : ‖y‖ < R / 2 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hy
    exact (heq y hy'.le (show E from a) (show E from b)).trans
      (intrinsicFrameMetric_apply g hEnorm p y (show E from a) (show E from b))
  · intro v w
    rw [heq 0 (by simpa using (show 0 ≤ R / 2 by positivity)), intrinsicFrameMetric_zero]
    rfl

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
