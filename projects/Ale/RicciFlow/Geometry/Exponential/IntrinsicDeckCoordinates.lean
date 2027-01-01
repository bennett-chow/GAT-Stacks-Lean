/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicDeckFrame
import RicciFlow.Geometry.Exponential.IntrinsicFrameCoordinatesEstimate
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopMetric

/-! # Coordinate differential and affine displacement of actual deck maps

The actual radial-frame differential and the quadratic coframe estimate
control ordinary coordinate differentials relative to inverse holonomy.
Integrating on the actual radial segment gives affine displacement control.
-/

noncomputable section
open Bundle Set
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

/-- The actual coordinate differential of a deck map is quadratically close
to inverse loop rotation on the controlled ball. -/
theorem norm_fderiv_intrinsicShortLoopDeck_sub_rotation_symm_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (he0 : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
    (hcomp : ∀ y ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner y v v ∧ G.inner y v v ≤ 2 * ‖v‖ ^ 2)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    (a : IntrinsicShortLoop g hEnorm p R) {x : E}
    (hbudget : ‖(a : E)‖ + 2 * ‖x‖ < R) :
    let D := intrinsicShortLoopDeck g hEnorm p hloc a
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a
    ‖fderiv ℝ D x - A.symm.toContinuousLinearMap‖ ≤
      216 * K * (‖(a : E)‖ + ‖x‖) ^ 2 := by
  let D := intrinsicShortLoopDeck g hEnorm p hloc a
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a
  let θ : E → E →L[ℝ] E := fun y => (e y).symm.toContinuousLinearMap.comp
    (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap
  let B := (e (D x)).symm.toContinuousLinearMap.comp
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D x).comp (e x).toContinuousLinearMap)
  have hax : ‖(a : E)‖ + ‖x‖ < R := by linarith [norm_nonneg x]
  have hc : ‖D x‖ ≤ ‖(a : E)‖ + ‖x‖ :=
    intrinsicShortLoopDeck_norm_le g hEnorm p hloc a hax
  have hxR : x ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg (a : E)]
  have hcR : D x ∈ Metric.ball (0 : E) R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hc.trans_lt hax
  have hθ (y : E) (hy : y ∈ Metric.ball (0 : E) R) :
      ‖θ y - ContinuousLinearMap.id ℝ E‖ ≤ 24 * K * ‖y‖ ^ 2 :=
    norm_intrinsicRadialFrame_inverse_coordinates_sub_id_le g hEnorm p G hK.le hmetric
      (fun y hy v => (hcomp y hy v).2) e he ho he0 hrad hframe hy
  have hθnorm (y : E) (hy : y ∈ Metric.ball (0 : E) R) (v : E) :
      ‖θ y v‖ ≤ 2 * ‖v‖ := by
    have hh := ho y (θ y v) (θ y v)
    have hev : e y (θ y v) = (NormedSpace.fromTangentSpace y).symm v :=
      (e y).apply_symm_apply _
    rw [hev, real_inner_self_eq_norm_sq] at hh
    have hsq : ‖θ y v‖ ^ 2 = G.inner y v v := hh.symm
    have hu := (hcomp y hy v).2
    nlinarith [norm_nonneg (θ y v), norm_nonneg v, sq_nonneg ‖v‖]
  have hB : ‖B - A.symm.toContinuousLinearMap‖ ≤
      36 * K * (‖D x‖ + ‖x‖) * ‖x‖ :=
    norm_intrinsicShortLoopDeck_frame_differential_sub_rotation_symm_le
      g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad a hbudget
  have hD : ‖fderiv ℝ D x‖ ≤ 2 :=
    norm_fderiv_intrinsicShortLoopDeck_le_two g hEnorm p hloc G hmetric hcomp a hax
  have hid (v : E) : θ (D x) (fderiv ℝ D x v) = B (θ x v) := by
    have hev : e x (θ x v) = (NormedSpace.fromTangentSpace x).symm v :=
      (e x).apply_symm_apply _
    change θ (D x) (fderiv ℝ D x v) =
      (e (D x)).symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D x (e x (θ x v)))
    rw [hev, mfderiv_eq_fderiv]
    rfl
  change ‖fderiv ℝ D x - A.symm.toContinuousLinearMap‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖fderiv ℝ D x v - A.symm v‖ ≤ _
  have hfirst : ‖fderiv ℝ D x v - θ (D x) (fderiv ℝ D x v)‖ ≤
      (24 * K * ‖D x‖ ^ 2) * (2 * ‖v‖) := by
    rw [norm_sub_rev]
    exact ((θ (D x) - ContinuousLinearMap.id ℝ E).le_opNorm (fderiv ℝ D x v)).trans
      (mul_le_mul (hθ _ hcR)
        (((fderiv ℝ D x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hD (norm_nonneg v))) (norm_nonneg _) (by positivity))
  have hsecond : ‖B (θ x v) - A.symm (θ x v)‖ ≤
      (36 * K * (‖D x‖ + ‖x‖) * ‖x‖) * (2 * ‖v‖) :=
    ((B - A.symm.toContinuousLinearMap).le_opNorm (θ x v)).trans
      (mul_le_mul hB (hθnorm x hxR v) (norm_nonneg _) (by positivity))
  have hthird : ‖A.symm (θ x v) - A.symm v‖ ≤ (24 * K * ‖x‖ ^ 2) * ‖v‖ := by
    rw [← map_sub, A.symm.norm_map]
    exact ((θ x - ContinuousLinearMap.id ℝ E).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hθ x hxR) (norm_nonneg v))
  have hsum := norm_add_le
    (fderiv ℝ D x v - θ (D x) (fderiv ℝ D x v))
    ((B (θ x v) - A.symm (θ x v)) + (A.symm (θ x v) - A.symm v))
  have heq : (fderiv ℝ D x v - θ (D x) (fderiv ℝ D x v)) +
      ((B (θ x v) - A.symm (θ x v)) + (A.symm (θ x v) - A.symm v)) =
        fderiv ℝ D x v - A.symm v := by rw [hid]; abel
  rw [heq] at hsum
  apply (hsum.trans (add_le_add (le_refl _) (norm_add_le _ _))).trans
  apply (add_le_add hfirst (add_le_add hsecond hthird)).trans
  have hnon : 0 ≤ ‖(a : E)‖ + ‖x‖ := by positivity
  have hxle : ‖x‖ ≤ ‖(a : E)‖ + ‖x‖ := le_add_of_nonneg_left (norm_nonneg _)
  calc
    _ ≤ (24 * K * (‖(a : E)‖ + ‖x‖) ^ 2) * (2 * ‖v‖) +
        ((36 * K * ((‖(a : E)‖ + ‖x‖) + (‖(a : E)‖ + ‖x‖)) *
          (‖(a : E)‖ + ‖x‖)) * (2 * ‖v‖) +
          (24 * K * (‖(a : E)‖ + ‖x‖) ^ 2) * ‖v‖) := by gcongr
    _ = _ := by ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
