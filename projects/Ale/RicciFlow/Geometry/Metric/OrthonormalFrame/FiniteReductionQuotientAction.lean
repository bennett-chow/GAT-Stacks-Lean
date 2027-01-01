/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionComponentAction
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionComponentDegree
import RicciFlow.Topology.Manifold.CoveringDeck
import Mathlib.Topology.Covering.Quotient

/-! # The canonical smooth normal action on a finite component cover

The previously constructed homeomorphism homomorphism induces the actual
group action. Its unique fiber transport proves freeness and exact orbit
fibers; the original covering projection is therefore a quotient covering.
All smoothness uses the same canonical covering atlas.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology Pointwise
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {ι : Type*} (A : SmoothCoframeAtlas I F V ι) (K : Subgroup (F ≃ₗᵢ[ℝ] F))
  (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ K)

/-- The literal component deck homeomorphisms viewed as a group action.
This is explicit data and does not install a global action instance. -/
@[instance_reducible] def componentDeckMulAction (z₀ : (A.reductionCore K hK).TotalSpace) :
    MulAction (A.componentDeckSubgroup K hK z₀) (connectedComponent z₀) :=
  MulAction.compHom _ (A.componentDeckHom K hK z₀)

/-- The canonical component deck action is free, by unique actual fiber
transport in the original principal reduction. -/
theorem componentDeck_isCancelSMul (z₀ : (A.reductionCore K hK).TotalSpace) :
    let _ := A.componentDeckMulAction K hK z₀
    IsCancelSMul (A.componentDeckSubgroup K hK z₀) (connectedComponent z₀) := by
  let _ := A.componentDeckMulAction K hK z₀
  refine { right_cancel' := ?_ }
  intro a b z hab
  obtain ⟨c, _, hc⟩ := A.existsUnique_componentDeck_of_projection_eq K hK z₀ z.1
    (A.componentDeckHomeomorph K hK z₀ b z).1 z.2
    (A.componentDeckHomeomorph K hK z₀ b z).2 rfl
  exact (hc a (congrArg Subtype.val hab)).trans (hc b rfl).symm

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [Finite K]

/-- The literal component projection is the quotient covering by its actual
finite component-preserving deck subgroup. -/
theorem componentDeck_isQuotientCoveringMap (z₀ : (A.reductionCore K hK).TotalSpace) :
    let _ := A.componentDeckMulAction K hK z₀
    IsQuotientCoveringMap
      (fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z)
      (A.componentDeckSubgroup K hK z₀) := by
  let _ := A.componentDeckMulAction K hK z₀
  have hc := A.reduction_connected_component_cover K hK z₀
  have hcont : ContinuousConstSMul (A.componentDeckSubgroup K hK z₀)
      (connectedComponent z₀) := ⟨fun a => (A.componentDeckHomeomorph K hK z₀ a).continuous⟩
  have hfree := A.componentDeck_isCancelSMul K hK z₀
  apply (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
  refine ⟨hc.2.2.2.1, hc.2.2.2.2.1, hcont, hfree, ?_⟩
  intro x y
  constructor
  · intro hxy
    obtain ⟨a, ha, _⟩ := A.existsUnique_componentDeck_of_projection_eq K hK z₀
      y.1 x.1 y.2 x.2 hxy.symm
    exact ⟨a, Subtype.ext ha⟩
  · rintro ⟨a, rfl⟩
    rfl

/-- The original component deck action is smooth for the actual canonical
covering manifold atlas; no replacement action is introduced. -/
theorem componentDeck_contMDiffConstSMul [IsManifold I ∞ M]
    (z₀ : (A.reductionCore K hK).TotalSpace) :
    let _ := A.componentDeckMulAction K hK z₀
    let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
    let _ := coveringChartedSpace (H := H) hp.isLocalHomeomorph
    ContMDiffConstSMul I ∞ (A.componentDeckSubgroup K hK z₀)
      (connectedComponent z₀) := by
  let _ := A.componentDeckMulAction K hK z₀
  let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
  let _ := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  exact ⟨fun a => (hp.isLocalHomeomorph.deckDiffeomorph I
    (A.componentDeckHomeomorph K hK z₀ a) (fun _ => rfl)).contMDiff⟩

end FiberBundle.SmoothCoframeAtlas
