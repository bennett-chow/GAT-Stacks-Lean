/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopLift
import RicciFlow.Geometry.Exponential.IntrinsicFrameComparison

/-! # Radial-frame error for the actual short-loop product

The reversed second leg identifies the endpoint of actual transport with the
first factor. Thus the error controls the already constructed multiplication.
The estimate is quadratic in the common length scale; no sharp area estimate
proportional to the product of the two factor lengths is asserted here.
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

/-- Actual short-loop multiplication has an orthogonal radial-frame error
bounded by the curvature and the controlled lengths. The returned error is
tied to the product by the exact endpoint identity. -/
theorem exists_intrinsicShortLoopMul_frame_error
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    (a b : IntrinsicShortLoop g hEnorm p R) (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hbudget : ‖(a : E)‖ + 2 * ‖(b : E)‖ < R) :
    let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
    ∃ U : E ≃L[ℝ] E,
      (∀ v w, inner ℝ (U v) (U w) = inner ℝ v w) ∧
      ‖U.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤
        36 * K * (‖(c : E)‖ + ‖(b : E)‖) * ‖(b : E)‖ ∧
      ∀ v w : E,
        (show E from mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) c (e c w)) =
          mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) b (e b v) →
        (show E from mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) a (e a (U w))) =
          mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) 0 (e 0 v) := by
  dsimp only
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  have hsum : ‖(c : E)‖ + ‖(b : E)‖ < R := by
    have hc := intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
    change ‖(c : E)‖ ≤ _ at hc
    linarith
  obtain ⟨η, T, hc, hη, _, _, hT0, hTm, hTc, hTp, hb⟩ :=
    exists_intrinsic_radial_lift_transport g hEnorm hK hsec p hR G e he ho hframe hsum
      (c.property.2.trans b.property.2.symm)
  have hend : η 1 = (a : E) := by
    have hh := hη.eqOn zero_le_one Metric.isOpen_ball hloc
      (intrinsicShortLoopMul_reverse_lift g hEnorm p hloc a b hab)
      (right_mem_Icc.mpr zero_le_one)
    simpa only [sub_self, zero_smul, intrinsicShortLoopDeck_zero] using hh
  let U := ((e (η 0)).trans (T 1)).trans (e (η 1)).symm
  refine ⟨U, ?_, hb, ?_⟩
  · exact frame_transport_coordinates_inner G (η 0) (η 1) (e (η 0)) (e (η 1))
      (T 1) (ho (η 0)) (ho (η 1)) (hTm 1)
  · intro v w hstart
    have hmet (x : E) (hx : x ∈ Metric.ball (0 : E) R) (u v : E) :
        G.inner x u v = g.inner (intrinsicFramedExp g hEnorm p x)
          (mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) x u)
          (mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) x v) :=
      (hmetric x hx u v).trans (intrinsicFrameMetric_apply g hEnorm p x u v)
    have heq : EqOn ((intrinsicFramedExp g hEnorm p) ∘ η)
        (fun t : ℝ => intrinsicFramedExp g hEnorm p ((1 - t) • (b : E)))
        (Icc (0 : ℝ) 1) := fun t ht =>
      (hη.2.2 t ht).2.trans (intrinsicFramedExp_smul g hEnorm p b (1 - t)).symm
    have hstart' : (show E from mfderiv 𝓘(ℝ, E) I
        (intrinsicFramedExp g hEnorm p) (η 0) (e (η 0) w)) =
        mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) b (e b v) :=
      (congrArg (fun x : E => (show E from mfderiv 𝓘(ℝ, E) I
        (intrinsicFramedExp g hEnorm p) x (e x w))) hη.2.1).trans hstart
    have hh := parallel_transport_endpoint_eq_of_reverse_radial_lift G g
      (intrinsicFrame_smooth g hEnorm p) hloc hmet e he hrad hc hη.mapsTo
      (show (b : E) ∈ Metric.ball (0 : E) R by
        simpa only [Metric.mem_ball, dist_zero_right] using b.property.1)
      heq T hT0 hTc hTp v w hstart'
    have hU : (show E from e (η 1) (U w)) = T 1 (e (η 0) w) := by
      simp only [U, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      rfl
    have hh' : (show E from mfderiv 𝓘(ℝ, E) I
        (intrinsicFramedExp g hEnorm p) (η 1) (e (η 1) (U w))) =
        mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) 0 (e 0 v) := by
      simpa only [hU] using! hh
    exact (congrArg (fun x : E => (show E from mfderiv 𝓘(ℝ, E) I
      (intrinsicFramedExp g hEnorm p) x (e x (U w)))) hend).symm.trans hh'

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
