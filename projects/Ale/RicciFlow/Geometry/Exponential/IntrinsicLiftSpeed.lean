/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.SectionalLoopLift

/-! # Actual metric and coordinate speeds of lifted radial paths

The intrinsic pullback metric speed is the actual projected metric speed.
The sectional-radius metric comparison then bounds the coordinate speed of
the constructed reverse radial lift. No speed estimate is supplied as input.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature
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

/-- Actual intrinsic pullback speed equals actual projected metric speed. -/
theorem intrinsicLift_metric_speedSq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {η : ℝ → E} {γ : ℝ → M} {t : ℝ}
    (hη : DifferentiableAt ℝ η t)
    (heq : (intrinsicFramedExp g hEnorm p ∘ η) =ᶠ[𝓝 t] γ) :
    intrinsicFrameMetric g hEnorm p (η t) (deriv η t) (deriv η t) =
      g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)
  have hc := congrArg (fun D : ℝ →L[ℝ] E => D 1)
    (mfderiv_comp t ((intrinsicFrame_smooth g hEnorm p).mdifferentiable
      (by simp) (η t)) hη.mdifferentiableAt)
  have hv : (show E from mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p)
        (η t) (deriv η t)) = (show E from mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
    calc
      _ = (show E from mfderiv 𝓘(ℝ, ℝ) I (intrinsicFramedExp g hEnorm p ∘ η) t 1) := by
        symm
        simpa only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hc
      _ = _ := congrArg (fun D : ℝ →L[ℝ] E => D 1) hd
  exact (intrinsicFrameMetric_apply g hEnorm p (η t) (deriv η t) (deriv η t)).trans
    (congrArg₂ (fun (x : M) (v : E) => g.inner x v v) heq.eq_of_nhds hv)

/-- Sectional pinching bounds the actual coordinate speed of a smooth lifted
reverse radial segment by twice its launch norm. -/
theorem norm_deriv_intrinsic_radial_reverse_lift_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    {y z : E} {η : ℝ → E} (hc : ContDiff ℝ ∞ η)
    (hη : isLiftOn (intrinsicFramedExp g hEnorm p)
      (fun s : ℝ => intrinsicGeodesic g hEnorm p (normalFrame g p z) (1 - s))
      (Metric.ball (0 : E) R) y 0 1 η)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ‖deriv η t‖ ≤ 2 * ‖z‖ := by
  have heq : EqOn (intrinsicFramedExp g hEnorm p ∘ η)
      (fun s : ℝ => intrinsicGeodesic g hEnorm p (normalFrame g p z) (1 - s))
      (Icc (0 : ℝ) 1) := fun s hs => (hη.2.2 s hs).2
  have hs := intrinsicLift_metric_speedSq g hEnorm p (hc.differentiable (by simp) t)
    (heq.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2))
  rw [intrinsicRadial_reverse_speedSq] at hs
  have hb := ((intrinsicFrame_control_of_sectional_bound g hEnorm hK hsec p).1
    (η t) (Metric.ball_subset_ball hR (hη.mapsTo (Ioo_subset_Icc_self ht))) (deriv η t)).1
  rw [hs] at hb
  nlinarith [norm_nonneg (deriv η t), norm_nonneg z, sq_nonneg (‖deriv η t‖ - ‖z‖)]

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
