/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSourceComponent
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

/-! # Comparison charts enter the selected closed source component

Continuity and connectedness of a comparison neighborhood containing the pole
place its entire image in the pole component. Restriction to the actual open
component is then an actual partial diffeomorphism with unchanged ambient map.
-/
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N]

/-- A connected smooth comparison neighborhood goes into the same source
component as its pole. No global connectedness of the source is needed. -/
theorem comparison_image_subset_pole_component
    (Φ : PartialDiffeomorph I I M N ∞) {V : Set M} (hV : IsPreconnected V)
    (hsource : V ⊆ Φ.source) {o : M} (ho : o ∈ V) :
    (Φ : M → N) '' V ⊆ connectedComponent (Φ o) := by
  have himage := hV.image Φ (Φ.contMDiffOn_toFun.continuousOn.mono hsource)
  exact himage.subset_connectedComponent (mem_image_of_mem _ ho)

/-- Codomain restriction is performed by composing with the inverse of the
actual open-submanifold inclusion. -/
def componentComparisonMap (Φ : PartialDiffeomorph I I M N ∞)
    (U : TopologicalSpace.Opens N) (hU : Nonempty U) : PartialDiffeomorph I I M U ∞ :=
  Φ.trans (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I) U hU).symm

@[simp] theorem mem_componentComparisonMap_source
    (Φ : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens N) (hU : Nonempty U)
    (x : M) : x ∈ (componentComparisonMap Φ U hU).source ↔
      x ∈ Φ.source ∧ Φ x ∈ U := by
  change (x ∈ Φ.source ∧ Φ x ∈ (U.openPartialHomeomorphSubtypeCoe hU).target) ↔ _
  rw [U.openPartialHomeomorphSubtypeCoe_target]
  rfl

/-- The restricted comparison map represents exactly the same source point,
including at the selected pole, wherever its value lies in the component. -/
theorem componentComparisonMap_coe
    (Φ : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens N) (hU : Nonempty U)
    {x : M} (hx : Φ x ∈ U) : (componentComparisonMap Φ U hU x : N) = Φ x := by
  let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := I) U hU
  change inc (inc.symm (Φ x)) = Φ x
  apply inc.right_inv'
  change Φ x ∈ (U.openPartialHomeomorphSubtypeCoe hU).target
  rwa [U.openPartialHomeomorphSubtypeCoe_target]

end RicciFlow.VolumeDichotomy
