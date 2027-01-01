/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicRadialFrameCoordinates
import RicciFlow.Geometry.Metric.FrameCoordinatesEstimate

/-! # Quadratic control of the actual exponential coframe

Radial normalization is derived from the actual geodesics, and the first
structure equation turns the actual radial-frame derivative estimate into
quadratic closeness to ordinary coordinate covectors. No injectivity radius
or curvature-derivative bound is assumed.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Connection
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

/-- The actual radial frame in exponential coordinates has coframe error
at most `24*K*|x|²` under the usual metric and connection bounds. -/
theorem norm_intrinsicRadialFrame_inverse_coordinates_sub_id_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) {R K : ℝ} (hK : 0 ≤ K)
    (hmetric : ∀ y ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner y v w = intrinsicFrameMetric g hEnorm p y v w)
    (hupper : ∀ y ∈ Metric.ball (0 : E) R, ∀ v : E,
      G.inner y v v ≤ 2 * ‖v‖ ^ 2)
    (e : ∀ y : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) y)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun y => (⟨y, e y w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ y v w, G.inner y (e y v) (e y w) = inner ℝ v w)
    (he0 : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
    (hrad : ∀ y w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • y)
      (fun s => e (s • y) w) univ t = 0)
    (hframe : ∀ y ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun z => e z w) y
        ((NormedSpace.fromTangentSpace y).symm X)
      Real.sqrt (G.inner y Z Z) ≤ 18 * K * ‖y‖ * ‖X‖ * ‖w‖)
    {x : E} (hx : x ∈ Metric.ball (0 : E) R) :
    ‖(e x).symm.toContinuousLinearMap.comp
      (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ E‖ ≤ 24 * K * ‖x‖ ^ 2 := by
  have hradial (y : E) (hy : y ∈ Metric.ball (0 : E) R) :=
    intrinsicRadialFrame_symm_apply_radial g hEnorm p G hmetric e he he0 hrad hy
  have hu (y : E) (hy : y ∈ Metric.ball (0 : E) R) (v : E) :
      G.inner y v v ≤ (2 : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    exact (hupper y hy v).trans (by nlinarith [sq_nonneg ‖v‖])
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t • x ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt
      (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  have hh := norm_frame_inverse_coordinates_sub_id_le G e he ho Metric.isOpen_ball
    hradial (show 0 ≤ 18 * K by positivity) (by norm_num : (0 : ℝ) ≤ 2)
    hu hframe x hseg
  convert hh using 1
  ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
