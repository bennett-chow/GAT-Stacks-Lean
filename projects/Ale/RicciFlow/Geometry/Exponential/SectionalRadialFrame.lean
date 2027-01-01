/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.SectionalMetricExtension
import RicciFlow.Geometry.Metric.RadialFrame

/-! # Controlled radial frames on the dimensional exponential ball

The metric and the frame below are constructed together. On the controlled
ball the metric is the actual exponential pullback, even when the exponential
map is not injective. The complete extension supplies a global radial frame;
its Levi-Civita derivative on that ball is at most `18*K*|x|*|X|*|w|`.
No derivative bound on curvature or injectivity-radius hypothesis is used.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Connection Curvature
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

/-- One actual exponential metric and one actual orthonormal radial frame on a
dimensionally prescribed ball, with the quantitative Levi-Civita bound. -/
theorem exists_controlled_intrinsic_radial_frame
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M) :
    let r := (sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K) / 2
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E,
    ∃ e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      RiemannianMetricComplete G ∧
      (∀ z : E, ‖z‖ ≤ r → ∀ v w : E,
        G.inner z v w = intrinsicFrameMetric (I := I) g hEnorm p z v w) ∧
      (∀ z : E, ‖z‖ ≤ r → ∀ v : E,
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner z v v ∧ G.inner z v v ≤ 2 * ‖v‖ ^ 2) ∧
      e 0 = (NormedSpace.fromTangentSpace (0 : E)).symm ∧
      (∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E))) ∧
      (∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w) ∧
      (∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
        (fun s => e (s • x) w) univ t = 0) ∧
      ∀ x ∈ Metric.ball (0 : E) r, ∀ X w : E,
        let Z := (LeviCivita G) (fun y => e y w) x
          ((NormedSpace.fromTangentSpace x).symm X)
        Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖ := by
  obtain ⟨G, hc, heq, hb, hs, hzero⟩ :=
    exists_complete_intrinsic_frame_metric_of_sectional_bound g hEnorm hK hsec p
  have hupper (x : E)
      (hx : x ∈ Metric.ball (0 : E)
        ((sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K) / 2)) (X : E) :
      G.inner x ((NormedSpace.fromTangentSpace x).symm X)
        ((NormedSpace.fromTangentSpace x).symm X) ≤ 2 * ‖X‖ ^ 2 := by
    have hx' : ‖x‖ ≤ (sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K) / 2 :=
      (by simpa only [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < _).le
    exact (hb x hx' X).2
  obtain ⟨e, he0, he, ho, hp, hbound⟩ :=
    exists_radial_frame_of_sectional_coordinate_bound G
      (NormedSpace.fromTangentSpace (0 : E)).symm
      (fun v w => hzero v w) hK.le (by norm_num : (0 : ℝ) ≤ 2) hs hupper
  refine ⟨G, e, hc, heq, hb, he0, he, ho, hp, ?_⟩
  intro x hx X w
  simpa only [show (9 : ℝ) * 2 = 18 by norm_num] using hbound x hx X w

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
