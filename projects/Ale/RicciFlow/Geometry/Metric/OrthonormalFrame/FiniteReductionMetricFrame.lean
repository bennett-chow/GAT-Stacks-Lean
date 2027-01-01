/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionSmooth
import RicciFlow.Geometry.Metric.FramePullback
import DifferentialGeometry.Topology.FiberBundle.Separation

/-! # The actual global orthonormal frame on a finite coframe cover

The inverse differential of the actual covering projection lifts the
smooth tautological frame. Its metric is the literal pullback metric and
its projection is the original coframe inverse, pointwise.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {ι : Type*} (A : SmoothCoframeAtlas I E (TangentSpace I : M → Type _) ι)
  (K : Subgroup (E ≃ₗᵢ[ℝ] E)) [Finite K]
  (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ K)

/-- The actual finite cover has a global smooth full orthonormal frame for
its pullback metric, with its projected vectors specified exactly. -/
theorem exists_reduction_orthonormal_frame (g : SmoothRiemannianMetric I M)
    (hinner : ∀ x v w, g.inner x v w = inner ℝ v w) :
    letI := coveringChartedSpace (H := H)
      (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph
    letI := covering_isManifold (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph I
    let p := (A.reductionCore K hK).proj
    let hp := covering_projection_isLocalDiffeomorph
      (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph I
    ∃ e : ∀ z : (A.reductionCore K hK).TotalSpace, E ≃L[ℝ] TangentSpace I z,
      (∀ w, ContMDiff I I.tangent ∞ (fun z => (⟨z, e z w⟩ : TangentBundle I _))) ∧
      (∀ z v w, (localPullMetric g p hp).inner z (e z v) (e z w) = inner ℝ v w) ∧
      ∀ z w, mfderiv I I p z (e z w) = (A.reductionCoframe K hK z.1 z.2).symm w := by
  let hp := (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph
  let := coveringChartedSpace (H := H) hp
  let := covering_isManifold hp I
  apply exists_orthonormal_frame_localPullMetric g
    (covering_projection_isLocalDiffeomorph hp I)
    (fun z => (A.reductionCoframe K hK z.1 z.2).symm.toLinearEquiv)
  · exact A.contMDiff_reductionFrame K hK
  · intro z v w
    rw [hinner]
    exact (A.reductionCoframe K hK z.1 z.2).symm.inner_map_map v w

end FiberBundle.SmoothCoframeAtlas
