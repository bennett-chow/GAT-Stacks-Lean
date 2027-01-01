/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotation
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopReverse
import RicciFlow.Geometry.Metric.ReverseRadialComparison

/-! # Exact rotations of reversed intrinsic loops

Actual radial parallel frames projected along exactly reversed base geodesics
have inverse endpoint rotations. This equality uses uniqueness of parallel
sections, with no curvature-smallness or approximate-product argument.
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
variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
  {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
    (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
  (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
  (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
  (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
  (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
    G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)

/-- Exact radial reversal gives the inverse actual orthogonal rotation. -/
theorem intrinsicShortLoopRotation_of_reverse
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    (a b : IntrinsicShortLoop g hEnorm p R)
    (hrev : ∀ t : ℝ, intrinsicFramedExp g hEnorm p (t • (b : E)) =
      intrinsicFramedExp g hEnorm p ((1 - t) • (a : E))) :
    intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric b =
      (intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).symm := by
  let F := intrinsicFramedExp g hEnorm p
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric
  let η : ℝ → E := fun t => t • (b : E)
  have hη : ContDiff ℝ ∞ η := by dsimp only [η]; fun_prop
  have hηball : MapsTo η (Icc (0 : ℝ) 1) (Metric.ball (0 : E) R) := by
    intro t ht
    simp only [η, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg (b : E)) ht.2).trans_lt b.property.1
  have hmet (x : E) (hx : x ∈ Metric.ball (0 : E) R) (v w : E) :
      G.inner x v w = g.inner (F x) (mfderiv 𝓘(ℝ, E) I F x v)
        (mfderiv 𝓘(ℝ, E) I F x w) :=
    (hmetric x hx v w).trans (intrinsicFrameMetric_apply g hEnorm p x v w)
  let T : ∀ t, TangentSpace 𝓘(ℝ, E) (η 0) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (η t) :=
    fun t => (e 0).symm.trans (e (η t))
  have hT0 (v : TangentSpace 𝓘(ℝ, E) (η 0)) : T 0 v = v := by
    change (e ((0 : ℝ) • (b : E)) : E ≃L[ℝ] E) ((e 0).symm v) = v
    rw [zero_smul]
    exact (e 0).apply_symm_apply v
  have hTc (v : TangentSpace 𝓘(ℝ, E) (η 0)) :
      ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
        (fun t => (⟨η t, T t v⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    (he ((e 0).symm v)).comp hη.contMDiff
  have hTp (v : TangentSpace 𝓘(ℝ, E) (η 0)) (t : ℝ) :
      (LeviCivita G).derivAlongWithin η (fun s => T s v) univ t = 0 :=
    hrad b ((e 0).symm v) t
  have hzero : (0 : E) ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_self]
    exact (norm_nonneg (a : E)).trans_lt a.property.1
  have hcomp (v : E) : A b (A a v) = v := by
    have hinit : (show E from mfderiv 𝓘(ℝ, E) I F (η 0) (e (η 0) (A a v))) =
        mfderiv 𝓘(ℝ, E) I F a (e a v) := by
      change (mfderiv 𝓘(ℝ, E) I F ((0 : ℝ) • (b : E)) : E →L[ℝ] E)
        ((e ((0 : ℝ) • (b : E)) : E ≃L[ℝ] E) (A a v)) = _
      rw [zero_smul]
      exact intrinsicShortLoopRotation_project g hEnorm p hloc G e ho hmetric a v
    have hh := parallel_transport_endpoint_eq_of_reverse_radial_lift G g
      (intrinsicFrame_smooth g hEnorm p) hloc hmet e he hrad hη hηball
      (show (a : E) ∈ Metric.ball (0 : E) R by
        simpa only [Metric.mem_ball, dist_zero_right] using a.property.1)
      (fun t _ => hrev t) T hT0 hTc hTp v (A a v) hinit
    have hend : (show E from mfderiv 𝓘(ℝ, E) I F b (e b (A a v))) =
        mfderiv 𝓘(ℝ, E) I F 0 (e 0 v) := by
      change (mfderiv 𝓘(ℝ, E) I F ((1 : ℝ) • (b : E)) : E →L[ℝ] E)
        ((e ((1 : ℝ) • (b : E)) : E ≃L[ℝ] E)
          ((e 0).symm ((e ((0 : ℝ) • (b : E)) : E ≃L[ℝ] E) (A a v)))) = _ at hh
      rw [one_smul, zero_smul, ContinuousLinearEquiv.symm_apply_apply] at hh
      exact hh
    apply (projectedFrame (hloc ⟨0, hzero⟩) (e 0)).injective
    simpa only [projectedFrame_apply] using!
      (intrinsicShortLoopRotation_project g hEnorm p hloc G e ho hmetric b (A a v)).trans hend
  apply LinearIsometryEquiv.ext
  intro v
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hcomp ((A a).symm v)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
