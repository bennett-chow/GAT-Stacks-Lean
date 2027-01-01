/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicRadialFrameTransition
import DifferentialGeometry.Geometry.Metric.OrthonormalFrame.LocalTrivialization
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Actual orthonormal coframes on exponential inverse branches

The projected radial frame is converted using the given Riemannian bundle
norm, whose inner product agrees with the explicit metric. A smooth inverse
branch then yields a smooth coframe on its domain. Values outside that domain
are arbitrary coframes and do not enter the smoothness assertion.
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


private def projectedFrameTo (y : Metric.ball (0 : E) R) (q : M) :
    E ≃L[ℝ] TangentSpace I q :=
  (projectedFrame (hloc y) (e y)).trans
    (tangentSpaceCast I (intrinsicFramedExp g hEnorm p y) q)

include ho hmetric in
private theorem projectedFrameTo_inner (y : Metric.ball (0 : E) R) (q : M)
    (hy : intrinsicFramedExp g hEnorm p y = q) (v w : E) :
    inner ℝ (projectedFrameTo g hEnorm p hloc e y q v)
      (projectedFrameTo g hEnorm p hloc e y q w) = inner ℝ v w := by
  rw [hEnorm.inner_eq]
  change g.inner q
    (show E from mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) y (e y v))
    (show E from mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) y (e y w)) = _
  have hh := congrArg (fun x : M => g.inner x
    (show E from mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) y (e y v))
    (show E from mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) y (e y w))) hy
  exact hh.symm.trans ((intrinsicFrameMetric_apply g hEnorm p y (e y v) (e y w)).symm.trans
    ((hmetric y y.property (e y v) (e y w)).symm.trans (ho y v w)))

/-- The coframe inverse to the actual projected radial frame at a point of an
exponential fiber, with the actual Riemannian norm on the target tangent space. -/
def intrinsicProjectedCoframe (y : Metric.ball (0 : E) R) (q : M)
    (hy : intrinsicFramedExp g hEnorm p y = q) : TangentSpace I q ≃ₗᵢ[ℝ] E :=
  ((projectedFrameTo g hEnorm p hloc e y q).toLinearEquiv.isometryOfInner
    (projectedFrameTo_inner g hEnorm p hloc G e ho hmetric y q hy)).symm

/-- The inverse coframe is the literal exponential differential of the radial frame. -/
theorem intrinsicProjectedCoframe_symm_apply (y : Metric.ball (0 : E) R) (q : M)
    (hy : intrinsicFramedExp g hEnorm p y = q) (w : E) :
    (show E from (intrinsicProjectedCoframe g hEnorm p hloc G e ho hmetric y q hy).symm w) =
      mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) y (e y w) := by
  change (show E from projectedFrame (hloc y) (e y) w) = _
  exact projectedFrame_apply _ _ _

/-- The coframe transition agrees exactly with the previously constructed
relative radial-frame coordinates, including the orientation of composition. -/
theorem intrinsicProjectedCoframe_transition (y z : Metric.ball (0 : E) R) (q : M)
    (hy : intrinsicFramedExp g hEnorm p y = q)
    (hz : intrinsicFramedExp g hEnorm p z = q) :
    (intrinsicProjectedCoframe g hEnorm p hloc G e ho hmetric y q hy).symm.trans
        (intrinsicProjectedCoframe g hEnorm p hloc G e ho hmetric z q hz) =
      intrinsicRadialFrameTransition g hEnorm p hloc G e ho hmetric y z
        (hy.trans hz.symm) := by
  ext v
  apply (intrinsicProjectedCoframe g hEnorm p hloc G e ho hmetric z q hz).symm.injective
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  exact (intrinsicProjectedCoframe_symm_apply g hEnorm p hloc G e ho hmetric y q hy v).trans
    ((intrinsicRadialFrameTransition_project g hEnorm p hloc G e ho hmetric y z
      (hy.trans hz.symm) v).symm.trans
      (intrinsicProjectedCoframe_symm_apply g hEnorm p hloc G e ho hmetric z q hz _).symm)

/-- Extend the actual coframe of an inverse branch by arbitrary coframes
outside its domain. The choice outside the domain has no regularity role. -/
def intrinsicBranchCoframe (U : Set M) (y : M → E)
    (hy : ∀ x ∈ U, y x ∈ Metric.ball (0 : E) R)
    (hright : ∀ x ∈ U, intrinsicFramedExp g hEnorm p (y x) = x) :
    ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] E := by
  classical
  exact fun x => if hx : x ∈ U then
    intrinsicProjectedCoframe g hEnorm p hloc G e ho hmetric ⟨y x, hy x hx⟩ x (hright x hx)
  else FiberBundle.linearIsometryEquivAt (F := E) (TangentSpace I) x

/-- On its domain the branch coframe is tied to the actual differential. -/
theorem intrinsicBranchCoframe_symm_apply (U : Set M) (y : M → E)
    (hy : ∀ x ∈ U, y x ∈ Metric.ball (0 : E) R)
    (hright : ∀ x ∈ U, intrinsicFramedExp g hEnorm p (y x) = x)
    {x : M} (hx : x ∈ U) (w : E) :
    (show E from (intrinsicBranchCoframe g hEnorm p hloc G e ho hmetric U y hy hright x
      ).symm w) = mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) (y x) (e (y x) w) := by
  classical
  simp only [intrinsicBranchCoframe, dite_eq_left hx]
  exact intrinsicProjectedCoframe_symm_apply g hEnorm p hloc G e ho hmetric
    ⟨y x, hy x hx⟩ x (hright x hx) w

/-- A smooth actual inverse branch gives a smooth orthonormal coframe, in the
existing tangent-bundle topology and with the given metric norm. -/
theorem contMDiffOn_intrinsicBranchCoframe_symm (U : Set M) (y : M → E)
    (hy : ∀ x ∈ U, y x ∈ Metric.ball (0 : E) R)
    (hright : ∀ x ∈ U, intrinsicFramedExp g hEnorm p (y x) = x)
    (hys : ContMDiffOn I 𝓘(ℝ, E) ∞ y U)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E))) (w : E) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, (intrinsicBranchCoframe g hEnorm p hloc G e ho hmetric U y hy hright x
        ).symm w⟩ : TangentBundle I M)) U := by
  have hs := ((intrinsicFrame_smooth g hEnorm p).contMDiff_tangentMap
    (m := ∞) (by simp)).comp_contMDiffOn ((he w).comp_contMDiffOn hys)
  apply hs.congr
  intro x hx
  apply Bundle.TotalSpace.ext (hright x hx).symm
  exact heq_of_eq (intrinsicBranchCoframe_symm_apply g hEnorm p hloc G e ho hmetric
    U y hy hright hx w)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
