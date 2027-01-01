/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionComponentDegree
import RicciFlow.Geometry.Metric.FiniteCoverDiameter
import DifferentialGeometry.Topology.Manifold.CoveringAtlas

/-! # Actual diameter of the connected finite coframe cover

The literal pullback metric has diameter at most four times the original
radius bound times the actual component stabilizer cardinality. The finite
fiber and all connected-cover hypotheses are constructed, not assumed.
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
  [CompactSpace M] [ConnectedSpace M]
section MetricFiberInstances

-- Lean scopes instance erasure to this section.
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {ι : Type*} (A : SmoothCoframeAtlas I E (TangentSpace I : M → Type _) ι)
  (K : Subgroup (E ≃ₗᵢ[ℝ] E)) [Finite K]
  (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ K)

/-- The literal metric on the actual connected component satisfies the
finite-cover diameter estimate with its exact deck subgroup cardinality. -/
theorem riemannianEDistOf_component_le
    (z₀ : (A.reductionCore K hK).TotalSpace) (g : SmoothRiemannianMetric I M)
    (q : M) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ x : M, riemannianEDistOf g x q ≤ ENNReal.ofReal D) :
    let p := fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z
    let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
    letI := coveringChartedSpace (H := H) hp.isLocalHomeomorph
    letI := covering_isManifold hp.isLocalHomeomorph I
    ∀ x y : connectedComponent z₀,
      riemannianEDistOf (localPullMetric g p
        (covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I)) x y ≤
        ENNReal.ofReal (4 * (Nat.card (A.componentDeckSubgroup K hK z₀) : ℝ) * D) := by
  have hc := A.reduction_connected_component_cover K hK z₀
  let hp := hc.2.2.2.1
  let := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let := covering_isManifold hp.isLocalHomeomorph I
  let : ConnectedSpace (connectedComponent z₀) := hc.2.1
  let : CompactSpace (connectedComponent z₀) := hc.2.2.1
  intro p _ x y
  have hloc := covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I
  let : Finite {z : connectedComponent z₀ // p z = q} :=
    Finite.of_equiv (A.componentDeckSubgroup K hK z₀) (A.componentFiberEquivDeck K hK z₀ q)
  have hd := riemannianEDistOf_le_four_mul_fiber_card_mul
    (localPullMetric g p hloc) g hloc hp rfl q hD hdiam x y
  exact hd.trans_eq (congrArg ENNReal.ofReal (by
    rw [A.card_component_fiber_eq_card_deck K hK z₀ q]))

end MetricFiberInstances
end FiberBundle.SmoothCoframeAtlas
