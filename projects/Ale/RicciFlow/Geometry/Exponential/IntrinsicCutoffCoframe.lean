/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicProjectedCoframe
import RicciFlow.Geometry.Exponential.IntrinsicCutoffChart

/-! # Actual smooth coframes of the retained cutoff charts

Each retained inverse branch gives the literal projected radial coframe.
These identifications keep the later weighted atlas and derivative estimate
tied to the same source geometry.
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



namespace IntrinsicCutoffChart
variable {g hEnorm p}
variable {r c : ℝ} {q : M} (C : IntrinsicCutoffChart g hEnorm p r c q) (hrR : r ≤ R)

/-- A retained inverse branch maps to the actual base point on its domain. -/
theorem point_image (i : C.branches) {x : M} (hx : x ∈ C.domain) :
    intrinsicFramedExp g hEnorm p ((C.inverseChart i).symm x) = x :=
  (congrFun (C.branch_data i i.property).1 ((C.inverseChart i).symm x)).trans
    ((C.inverseChart i).right_inv ((C.branch_data i i.property).2.1 hx))

/-- The coframe of a retained inverse branch is the actual radial-frame
projection on its domain, extended by arbitrary coframes elsewhere. -/
def coframe (i : C.branches) : ∀ x : M, TangentSpace I x ≃ₗᵢ[ℝ] E :=
  intrinsicBranchCoframe g hEnorm p hloc G e ho hmetric C.domain
    (fun x => ((C.inverseChart i).symm x : E))
    (fun x _ => Metric.ball_subset_ball hrR ((C.inverseChart i).symm x).property)
    (fun _ hx => C.point_image i hx)

/-- On its domain the retained chart coframe is exactly the projected coframe
of its actual inverse image, independent of the proof witnessing that point. -/
theorem coframe_eq_projected (i : C.branches) {x : M} (hx : x ∈ C.domain) :
    C.coframe hloc G e ho hmetric hrR i x =
      intrinsicProjectedCoframe g hEnorm p hloc G e ho hmetric
        ⟨((C.inverseChart i).symm x : E),
          Metric.ball_subset_ball hrR ((C.inverseChart i).symm x).property⟩ x
        (C.point_image i hx) := by
  classical
  simp only [coframe, intrinsicBranchCoframe, dite_eq_left hx]

/-- Actual projected vectors in a retained branch coframe. -/
theorem coframe_symm_apply (i : C.branches) {x : M} (hx : x ∈ C.domain) (w : E) :
    (show E from (C.coframe hloc G e ho hmetric hrR i x).symm w) =
      mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) ((C.inverseChart i).symm x)
        (e ((C.inverseChart i).symm x) w) := by
  rw [C.coframe_eq_projected hloc G e ho hmetric hrR i hx]
  exact intrinsicProjectedCoframe_symm_apply g hEnorm p hloc G e ho hmetric _ _ _ _

/-- The same retained branch coframes are actual smooth tangent-bundle sections. -/
theorem contMDiffOn_coframe_symm
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (i : C.branches) (w : E) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, (C.coframe hloc G e ho hmetric hrR i x).symm w⟩ : TangentBundle I M))
      C.domain :=
  contMDiffOn_intrinsicBranchCoframe_symm g hEnorm p hloc G e ho hmetric C.domain _ _ _
    (C.branch_data i i.property).2.2 he w

end IntrinsicCutoffChart
end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
