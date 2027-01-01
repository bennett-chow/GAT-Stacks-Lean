/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.Orthogonal.LowDimension
import RicciFlow.Geometry.Metric.OrthonormalFrame.LocalAtlas
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionTorsionFree
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond

/-! # An exact parallel-frame cover in dimensions zero and one

The entire orthogonal group has at most two elements. The ordinary local
orthonormal coframes therefore already form a finite reduction. Its canonical
connected cover has the original pullback metric, a genuine smooth parallel
frame, zero torsion, and exact original orthogonal deck rows. No curvature,
diameter, Sobolev estimate, or perturbation is needed.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.SmoothRiemannianMetric
open Geometry.Riemannian Geometry.Curvature DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
section MetricFiberInstances
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A compact connected metric manifold of dimension at most one has an
actual connected normal parallel-frame cover of degree at most two, with
its literal original pullback metric and zero torsion. -/
theorem exists_finite_torsionFree_parallel_cover_of_finrank_le_one
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E ≤ 1)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
      ⟨g.inner, g.contMDiff, (isMetricNorm_of_riemannianBundle g).inner_eq⟩
    ∃ J : Subgroup (E ≃ₗᵢ[ℝ] E), ∃ hJ : Finite J,
      letI := hJ
      Nat.card J ≤ 2 ∧
    ∃ S : FiberBundle.SmoothCoframeAtlas I E (TangentSpace I) M,
    ∃ htrans : ∀ i j x, x ∈ S.domain i → x ∈ S.domain j →
      (S.coframe i x).symm.trans (S.coframe j x) ∈ J,
    ∃ z₀ : (S.reductionCore J htrans).TotalSpace,
      ConnectedSpace (connectedComponent z₀) ∧ CompactSpace (connectedComponent z₀) ∧
      S.HasTorsionFreeComponentParallelism J htrans b z₀ g := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff, hnorm.inner_eq⟩
  let : Finite (E ≃ₗᵢ[ℝ] E) := LinearIsometryEquiv.finite_of_finrank_le_one hdim
  let J : Subgroup (E ≃ₗᵢ[ℝ] E) := ⊤
  have hJ : Finite J := inferInstance
  have hcard : Nat.card J ≤ 2 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (LinearIsometryEquiv.natCard_le_two_of_finrank_le_one hdim)
  let S := Classical.choose
    (FiberBundle.exists_smoothCoframeAtlas (I := I) (F := E) (B := M) (TangentSpace I))
  have htrans : ∀ i j x, x ∈ S.domain i → x ∈ S.domain j →
      (S.coframe i x).symm.trans (S.coframe j x) ∈ J := by
    intros
    exact Subgroup.mem_top _
  let q : M := Classical.choice inferInstance
  let z₀ : (S.reductionCore J htrans).TotalSpace := ⟨q, (1 : J)⟩
  have hC := S.reduction_connected_component_cover J htrans z₀
  refine ⟨J, hJ, hcard, S, htrans, z₀, hC.2.1, hC.2.2.1, ?_⟩
  exact S.hasTorsionFreeComponentParallelism_of_finrank_le_one J htrans b z₀ g
    (fun x v w => (hnorm.inner_eq x v w).symm) hdim

end MetricFiberInstances
end DifferentialGeometry.SmoothRiemannianMetric
