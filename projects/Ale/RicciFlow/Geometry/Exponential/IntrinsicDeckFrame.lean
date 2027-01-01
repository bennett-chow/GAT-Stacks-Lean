/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotation
import RicciFlow.Geometry.Exponential.IntrinsicFrameComparison

/-! # The actual short-loop deck differential in radial frames

The reversed radial path from an arbitrary deck image ends at the loop
endpoint. Actual parallel transport along this lift controls the differential
in the actual radial frames, relative to the inverse loop rotation.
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

/-- The deck map lifts the reverse radial path from any allowed endpoint
back to its actual loop endpoint. -/
theorem intrinsicShortLoopDeck_reverse_lift
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (a : IntrinsicShortLoop g hEnorm p R) b (hab : ‖(a : E)‖ + ‖b‖ < R) :
    isLiftOn (intrinsicFramedExp g hEnorm p)
      (fun t : ℝ => intrinsicGeodesic g hEnorm p (normalFrame g p b) (1 - t))
      (Metric.ball (0 : E) R) (intrinsicShortLoopDeck g hEnorm p hloc a b) 0 1
      (fun t : ℝ => intrinsicShortLoopDeck g hEnorm p hloc a ((1 - t) • b)) := by
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(1 - t) • b‖ ≤ ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(a : E)‖ + ‖(1 - t) • b‖ < R := by linarith [hr t ht]
  refine ⟨?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · have hd := intrinsicShortLoopDeck_isLocalDiffeomorphOn g hEnorm p hloc a
    apply hd.contMDiffOn.continuousOn.comp (by fun_prop)
    intro t ht
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hb t ht]
  · simp only [sub_zero, one_smul]
  · simp only [Metric.mem_ball, dist_zero_right]
    exact (intrinsicShortLoopDeck_norm_le g hEnorm p hloc a (hb t ht)).trans_lt (hb t ht)
  · exact (intrinsicShortLoopDeck_proj g hEnorm p hloc a (hb t ht)).trans
      (intrinsicFramedExp_smul g hEnorm p b (1 - t))


/-- The actual deck differential, expressed in actual radial frames, differs
from inverse loop holonomy by the controlled reverse-lift transport error. -/
theorem norm_intrinsicShortLoopDeck_frame_differential_sub_rotation_symm_le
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
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    (a : IntrinsicShortLoop g hEnorm p R) {x : E}
    (hbudget : ‖(a : E)‖ + 2 * ‖x‖ < R) :
    let D := intrinsicShortLoopDeck g hEnorm p hloc a
    let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a
    ‖(e (D x)).symm.toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D x).comp (e x).toContinuousLinearMap) -
      A.symm.toContinuousLinearMap‖ ≤ 36 * K * (‖D x‖ + ‖x‖) * ‖x‖ := by
  let D := intrinsicShortLoopDeck g hEnorm p hloc a
  let F := intrinsicFramedExp g hEnorm p
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a
  let B := (e (D x)).symm.toContinuousLinearMap.comp
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D x).comp (e x).toContinuousLinearMap)
  have hax : ‖(a : E)‖ + ‖x‖ < R := by linarith [norm_nonneg x]
  have hsum : ‖D x‖ + ‖x‖ < R := by
    have hh := intrinsicShortLoopDeck_norm_le g hEnorm p hloc a hax
    change ‖D x‖ ≤ _ at hh
    linarith
  obtain ⟨η, T, hc, hη, _, _, hT0, hTm, hTc, hTp, hb⟩ :=
    exists_intrinsic_radial_lift_transport g hEnorm hK hsec p hR G e he ho hframe
      hsum (intrinsicShortLoopDeck_proj g hEnorm p hloc a hax)
  have hend : η 1 = (a : E) := by
    have hh := hη.eqOn zero_le_one Metric.isOpen_ball hloc
      (intrinsicShortLoopDeck_reverse_lift g hEnorm p hloc a x hax)
      (right_mem_Icc.mpr zero_le_one)
    simpa only [sub_self, zero_smul, intrinsicShortLoopDeck_zero] using hh
  let U := ((e (η 0)).trans (T 1)).trans (e (η 1)).symm
  have hU := frame_transport_coordinates_inner G (η 0) (η 1) (e (η 0)) (e (η 1))
    (T 1) (ho (η 0)) (ho (η 1)) (hTm 1)
  have hUb : ‖U.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤
      36 * K * (‖D x‖ + ‖x‖) * ‖x‖ := hb
  have hxb : x ∈ Metric.ball (0 : E) (R - ‖(a : E)‖) := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hxR : x ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg (a : E)]
  have hzero : (0 : E) ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_self]
    exact (norm_nonneg (a : E)).trans_lt a.property.1
  have hD : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) D x :=
    ((intrinsicShortLoopDeck_isLocalDiffeomorphOn g hEnorm p hloc a)
      ⟨x, hxb⟩).mdifferentiableAt (by simp)
  have hproj : F ∘ D =ᶠ[nhds x] F := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxb] with y hy
    exact intrinsicShortLoopDeck_proj g hEnorm p hloc a (by
      have hy' : ‖y‖ < R - ‖(a : E)‖ := by
        simpa only [Metric.mem_ball, dist_zero_right] using hy
      linarith)
  have hstart (v : E) : (show E from mfderiv 𝓘(ℝ, E) I F (D x) (e (D x) (B v))) =
      mfderiv 𝓘(ℝ, E) I F x (e x v) := by
    have hev : e (D x) (B v) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D x (e x v) :=
      (e (D x)).apply_symm_apply _
    rw [hev]
    have hh := mfderiv_comp_apply x
      ((intrinsicFrame_smooth g hEnorm p).mdifferentiable (by simp) (D x)) hD (e x v)
    rw [hproj.mfderiv_eq] at hh
    exact hh.symm
  have hUB (v : E) : U (B v) = A.symm v := by
    have hmet (y : E) (hy : y ∈ Metric.ball (0 : E) R) (u v : E) :
        G.inner y u v = g.inner (F y) (mfderiv 𝓘(ℝ, E) I F y u)
          (mfderiv 𝓘(ℝ, E) I F y v) :=
      (hmetric y hy u v).trans (intrinsicFrameMetric_apply g hEnorm p y u v)
    have heq : EqOn (F ∘ η) (fun t : ℝ => F ((1 - t) • x)) (Icc (0 : ℝ) 1) :=
      fun t ht => (hη.2.2 t ht).2.trans (intrinsicFramedExp_smul g hEnorm p x (1 - t)).symm
    have hstart' : (show E from mfderiv 𝓘(ℝ, E) I F (η 0) (e (η 0) (B v))) =
        mfderiv 𝓘(ℝ, E) I F x (e x v) :=
      (congrArg (fun y : E => (show E from mfderiv 𝓘(ℝ, E) I F y
        (e y (B v)))) hη.2.1).trans (hstart v)
    have hh := parallel_transport_endpoint_eq_of_reverse_radial_lift G g
      (intrinsicFrame_smooth g hEnorm p) hloc hmet e he hrad hc hη.mapsTo hxR
      heq T hT0 hTc hTp v (B v) hstart'
    have hUw : (show E from e (η 1) (U (B v))) = T 1 (e (η 0) (B v)) := by
      simp only [U, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    have hh' : (show E from mfderiv 𝓘(ℝ, E) I F (η 1) (e (η 1) (U (B v)))) =
        mfderiv 𝓘(ℝ, E) I F 0 (e 0 v) := by
      simpa only [hUw] using! hh
    have hend' : (show E from mfderiv 𝓘(ℝ, E) I F a (e a (U (B v)))) =
        mfderiv 𝓘(ℝ, E) I F 0 (e 0 v) :=
      (congrArg (fun y : E => (show E from mfderiv 𝓘(ℝ, E) I F y
        (e y (U (B v))))) hend).symm.trans hh'
    apply A.injective
    rw [A.apply_symm_apply]
    apply (projectedFrame (hloc ⟨0, hzero⟩) (e 0)).injective
    simpa only [projectedFrame_apply] using!
      (intrinsicShortLoopRotation_project g hEnorm p hloc G e ho hmetric a (U (B v))).trans
        hend'
  have hBnorm (v : E) : ‖B v‖ = ‖v‖ := by
    let Ui := U.toLinearEquiv.isometryOfInner hU
    have hh : ‖U (B v)‖ = ‖B v‖ := Ui.norm_map (B v)
    rw [hUB, A.symm.norm_map] at hh
    exact hh.symm
  change ‖B - A.symm.toContinuousLinearMap‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖B v - A.symm v‖ ≤ _
  rw [← hUB, norm_sub_rev]
  exact ((U.toContinuousLinearMap - ContinuousLinearMap.id ℝ E).le_opNorm (B v)).trans
    ((mul_le_mul_of_nonneg_right hUb (norm_nonneg (B v))).trans_eq (by rw [hBnorm]))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
