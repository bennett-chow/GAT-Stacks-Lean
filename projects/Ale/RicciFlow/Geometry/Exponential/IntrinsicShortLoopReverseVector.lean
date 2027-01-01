/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotation
import RicciFlow.Geometry.Exponential.IntrinsicRadialFrameCoordinates

/-! # Exact coordinate vector of a reversed intrinsic loop

Differentiating the actual reversed geodesic and using radial normalization
identifies its initial vector with negative forward holonomy of the original
radial vector. This identity has no curvature error.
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

/-- Exact radial reversal negates the actual holonomy-transported launch vector. -/
theorem intrinsicShortLoop_reverse_eq_neg_rotation_apply
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ y : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) y)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun y => (⟨y, e y w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ y v w, G.inner y (e y v) (e y w) = inner ℝ v w)
    (hmetric : ∀ y ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner y v w = intrinsicFrameMetric g hEnorm p y v w)
    (he0 : ∀ w, e 0 w = (NormedSpace.fromTangentSpace (0 : E)).symm w)
    (hrad : ∀ y w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • y)
      (fun s => e (s • y) w) univ t = 0)
    (a b : IntrinsicShortLoop g hEnorm p R)
    (hrev : ∀ t : ℝ, intrinsicFramedExp g hEnorm p (t • (b : E)) =
      intrinsicFramedExp g hEnorm p ((1 - t) • (a : E))) :
    (b : E) = -(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a (a : E)) := by
  let F := intrinsicFramedExp g hEnorm p
  let A := intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a
  let β : ℝ → E := fun t => t • (b : E)
  let γ : ℝ → E := fun t => (1 - t) • (a : E)
  have hβ : HasDerivAt β (b : E) 0 := by
    simpa [β] using (hasDerivAt_id (0 : ℝ)).smul_const (b : E)
  have hγ : HasDerivAt γ (-(a : E)) 0 := by
    simpa [γ] using
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).smul_const (a : E)
  have hβv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β 0 1 =
      (NormedSpace.fromTangentSpace (β 0)).symm (b : E) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ β 0 1 = (b : E)
    rw [fderiv_apply_one_eq_deriv]
    exact hβ.deriv
  have hγv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1 =
      (NormedSpace.fromTangentSpace (γ 0)).symm (-(a : E)) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ γ 0 1 = -(a : E)
    rw [fderiv_apply_one_eq_deriv]
    exact hγ.deriv
  have hβchain := mfderiv_comp_apply (0 : ℝ)
    ((intrinsicFrame_smooth g hEnorm p).mdifferentiable (by simp) (β 0))
    hβ.differentiableAt.mdifferentiableAt (1 : ℝ)
  have hγchain := mfderiv_comp_apply (0 : ℝ)
    ((intrinsicFrame_smooth g hEnorm p).mdifferentiable (by simp) (γ 0))
    hγ.differentiableAt.mdifferentiableAt (1 : ℝ)
  have heq : F ∘ β = F ∘ γ := funext hrev
  have hder : (show E from mfderiv 𝓘(ℝ, E) I F 0
      ((NormedSpace.fromTangentSpace (0 : E)).symm (b : E))) =
      mfderiv 𝓘(ℝ, E) I F a ((NormedSpace.fromTangentSpace (a : E)).symm (-(a : E))) := by
    have hh := congrArg (fun f : ℝ → M => (show E from mfderiv 𝓘(ℝ, ℝ) I f 0 1)) heq
    have hb' : (show E from mfderiv 𝓘(ℝ, ℝ) I (F ∘ β) 0 1) =
        mfderiv 𝓘(ℝ, E) I F (β 0) ((NormedSpace.fromTangentSpace (β 0)).symm (b : E)) :=
      hβchain.trans (congrArg (mfderiv 𝓘(ℝ, E) I F (β 0)) hβv)
    have ha' : (show E from mfderiv 𝓘(ℝ, ℝ) I (F ∘ γ) 0 1) =
        mfderiv 𝓘(ℝ, E) I F (γ 0) ((NormedSpace.fromTangentSpace (γ 0)).symm (-(a : E))) :=
      hγchain.trans (congrArg (mfderiv 𝓘(ℝ, E) I F (γ 0)) hγv)
    let P (y v : E) : E := mfderiv 𝓘(ℝ, E) I F y
      ((NormedSpace.fromTangentSpace y).symm v)
    have hh' : P (β 0) (b : E) = P (γ 0) (-(a : E)) := hb'.symm.trans (hh.trans ha')
    change P 0 (b : E) = P (a : E) (-(a : E))
    simpa only [β, γ, zero_smul, sub_zero, one_smul] using hh'
  have haR : (a : E) ∈ Metric.ball (0 : E) R := by
    simpa only [Metric.mem_ball, dist_zero_right] using a.property.1
  have hradial := intrinsicRadialFrame_symm_apply_radial g hEnorm p G hmetric
    e he he0 hrad haR
  have hea : e a (a : E) = (NormedSpace.fromTangentSpace (a : E)).symm (a : E) :=
    (e a).symm_apply_eq.mp hradial |>.symm
  have hzero : (0 : E) ∈ Metric.ball (0 : E) R := by
    simp only [Metric.mem_ball, dist_self]
    exact (norm_nonneg (a : E)).trans_lt a.property.1
  apply (projectedFrame (hloc ⟨0, hzero⟩) (e 0)).injective
  change (show E from mfderiv 𝓘(ℝ, E) I F 0 (e 0 (b : E))) =
    mfderiv 𝓘(ℝ, E) I F 0 (e 0 (-A (a : E)))
  rw [he0]
  apply hder.trans
  have hh := intrinsicShortLoopRotation_project g hEnorm p hloc G e ho hmetric a (-(a : E))
  simpa only [map_neg, hea] using hh.symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
