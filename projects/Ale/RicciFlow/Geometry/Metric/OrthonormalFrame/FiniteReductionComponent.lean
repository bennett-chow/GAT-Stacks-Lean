/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionSmooth
import RicciFlow.Topology.Covering.ComponentRestriction
import DifferentialGeometry.Topology.FiberBundle.FiniteClosed
import DifferentialGeometry.Topology.FiberBundle.Compact
import DifferentialGeometry.Topology.FiberBundle.Separation
import DifferentialGeometry.Topology.Manifold.LocallyPathConnected

/-! # Connected finite coframe covers over a compact connected base

An actual connected component of the original principal reduction is compact,
open, and a surjective covering of the original base. Its degree is bounded by
the original finite subgroup, without assuming the total principal cover is
connected or changing the base metric.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {ι : Type*} (A : SmoothCoframeAtlas I F V ι) (K : Subgroup (F ≃ₗᵢ[ℝ] F)) [Finite K]
  (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ K)

/-- Every chosen actual connected component is a compact connected
surjective cover, with degree at most the original subgroup cardinality. -/
theorem reduction_connected_component_cover (z₀ : (A.reductionCore K hK).TotalSpace) :
    IsOpen (connectedComponent z₀) ∧ ConnectedSpace (connectedComponent z₀) ∧
      CompactSpace (connectedComponent z₀) ∧
      IsCoveringMap (fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z) ∧
      Function.Surjective (fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z) ∧
      ∀ x, Nat.card ((fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z) ⁻¹' {x}) ≤
        Nat.card K := by
  let R := (A.reductionCore K hK).TotalSpace
  let hp := A.reductionCore_isCoveringMap K hK
  let := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let : LocallyPathConnectedSpace R :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners I
  let : CompactSpace R :=
    DifferentialGeometry.Topology.FiberBundle.compactSpace_totalSpace (A.reductionCore K hK)
  have hfin (x : M) : ((A.reductionCore K hK).proj ⁻¹' {x}).Finite := by
    let e := ((A.reductionCore K hK).localTrivAt x).preimageSingletonHomeomorph
      ((A.reductionCore K hK).mem_localTrivAt_baseSet x)
    let : Finite ((A.reductionCore K hK).proj ⁻¹' {x}) := Finite.of_equiv K e.symm.toEquiv
    exact Set.toFinite _
  obtain ⟨hcover, hsurj, hcard⟩ := hp.connectedComponent_cover
    (DifferentialGeometry.Topology.FiberBundle.isClosedMap_projection_of_finite
      (A.reductionCore K hK)) hfin z₀
  refine ⟨isOpen_connectedComponent,
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent,
    isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact,
    hcover, hsurj, ?_⟩
  intro x
  exact (hcard x).trans_eq (A.card_reductionCore_fiber K hK x)

end FiberBundle.SmoothCoframeAtlas
