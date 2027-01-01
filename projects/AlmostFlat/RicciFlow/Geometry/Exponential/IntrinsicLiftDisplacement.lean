/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicLiftSpeed
import Mathlib.Analysis.Calculus.MeanValue

/-! # Coordinate displacement of an actual short radial lift

The actual pullback speed bound is integrated along the same constructed lift.
Continuity of its derivative extends the interior estimate to the endpoints.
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

/-- The actual reverse radial lift travels at most twice the radial launch
length in ordinary model coordinates. -/
theorem norm_intrinsic_radial_reverse_lift_sub_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    {y z : E} {η : ℝ → E} (hc : ContDiff ℝ ∞ η)
    (hη : isLiftOn (intrinsicFramedExp g hEnorm p)
      (fun s : ℝ => intrinsicGeodesic g hEnorm p (normalFrame g p z) (1 - s))
      (Metric.ball (0 : E) R) y 0 1 η) : ‖η 1 - y‖ ≤ 2 * ‖z‖ := by
  have hb : Ioo (0 : ℝ) 1 ⊆ {t | ‖deriv η t‖ ≤ 2 * ‖z‖} := fun t ht =>
    norm_deriv_intrinsic_radial_reverse_lift_le g hEnorm hK hsec p hR hc hη ht
  have hb' : Icc (0 : ℝ) 1 ⊆ {t | ‖deriv η t‖ ≤ 2 * ‖z‖} := by
    rw [← closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num)]
    exact closure_minimal hb (isClosed_le (hc.continuous_deriv (by simp)).norm continuous_const)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hc.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
    (fun t ht => hb' (Ico_subset_Icc_self ht))
  simpa only [hη.2.1] using hh

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
