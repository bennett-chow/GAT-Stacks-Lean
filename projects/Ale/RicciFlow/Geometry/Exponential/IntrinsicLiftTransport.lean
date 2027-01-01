/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicLiftSpeed
import RicciFlow.Geometry.Metric.FrameTransport

/-! # Controlled transport along the actual reverse radial lift

Sectional pinching constructs the lifted curve and bounds its coordinate speed.
The actual radial-frame derivative estimate then constructs genuine parallel
transport whose coordinate displacement has the required quadratic curvature
scale. The metric and frame are the same ones supplied to the estimate.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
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

/-- The constructed reverse radial lift has actual isometric parallel transport
with an explicit frame-coordinate bound. The frame derivative hypothesis is
produced by `exists_controlled_intrinsic_radial_frame` on half the curvature radius. -/
theorem exists_intrinsic_radial_lift_transport
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    {y z : E} (hsum : ‖y‖ + ‖z‖ < R)
    (himage : intrinsicFramedExp g hEnorm p y = intrinsicFramedExp g hEnorm p z) :
    ∃ η : ℝ → E, ∃ T : ∀ t,
        TangentSpace 𝓘(ℝ, E) (η 0) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (η t),
      ContDiff ℝ ∞ η ∧
      isLiftOn (intrinsicFramedExp g hEnorm p)
        (fun t : ℝ => intrinsicGeodesic g hEnorm p (normalFrame g p z) (1 - t))
        (Metric.ball (0 : E) R) y 0 1 η ∧
      intrinsicFramedExp g hEnorm p (η 1) = p ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖η t‖ ≤ ‖y‖ + ‖z‖) ∧
      (∀ v, T 0 v = v) ∧
      (∀ t v w, G.inner (η t) (T t v) (T t w) = G.inner (η 0) v w) ∧
      (∀ v, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun t => (⟨η t, T t v⟩ : TangentBundle 𝓘(ℝ, E) E))) ∧
      (∀ v t, (LeviCivita G).derivAlongWithin η (fun s => T s v) univ t = 0) ∧
      ‖(e (η 1)).symm.toContinuousLinearMap.comp
          ((T 1).toContinuousLinearMap.comp (e (η 0)).toContinuousLinearMap) -
        ContinuousLinearMap.id ℝ E‖ ≤ 36 * K * (‖y‖ + ‖z‖) * ‖z‖ := by
  obtain ⟨η, hc, hη, hp, hr⟩ :=
    exists_smooth_intrinsic_radial_reverse_lift g hEnorm hK hsec p hR hsum himage
  let C := 18 * K * (‖y‖ + ‖z‖)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hi : IntervalIntegrable (fun t => C * ‖deriv η t‖) volume 0 1 :=
    (continuous_const.mul (hc.continuous_deriv (by simp)).norm).intervalIntegrable 0 1
  obtain ⟨T, hT0, hTm, hTc, hTp, hTb⟩ :=
    exists_parallel_transport_with_frame_bound G e he ho hc zero_le_one
      (fun _ _ => hC) (fun t ht X w =>
        (hframe (η t) (hη.mapsTo (Ioo_subset_Icc_self ht)) X w).trans (by
          dsimp only [C]
          gcongr
          exact hr t (Ioo_subset_Icc_self ht))) hi
  refine ⟨η, T, hc, hη, hp, hr, hT0, hTm, hTc, hTp, hTb.trans ?_⟩
  calc
    (∫ t in (0 : ℝ)..1, C * ‖deriv η t‖) ≤ ∫ _t in (0 : ℝ)..1, C * (2 * ‖z‖) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi intervalIntegrable_const
      intro t ht
      exact mul_le_mul_of_nonneg_left
        (norm_deriv_intrinsic_radial_reverse_lift_le g hEnorm hK hsec p hR hc hη ht) hC
    _ = _ := by rw [intervalIntegral.integral_const]; dsimp only [C]; simp; ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
