import IndexTheory.Index.OrbitExcisionFrontier
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedFrontierRepresentatives
open Set Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [MulAction Circle Y] [ContinuousConstSMul Circle Y]

/-- Every point of the ENTIRE frontier of the original retained quotient image
has an actual retained upstairs frontier representative under the SAME map. -/
theorem exists_frontier_representative (e : X ≃ₜ Y) (T : Set X) (hc : IsCompact T)
    (hT : ∀ (z : Circle) y, z • y ∈ e '' T ↔ y ∈ e '' T)
    (q : Quotient (MulAction.orbitRel Circle Y))
    (hq : q ∈ frontier (Quotient.mk (MulAction.orbitRel Circle Y) '' (e '' T))) :
    ∃ x : X, x ∈ frontier T ∧ x ∈ T ∧
      Quotient.mk (MulAction.orbitRel Circle Y) (e x)=q := by
  rw [← OrbitExcisionFrontier.image_frontier_invariant (e '' T) hT,
    ← e.image_frontier T,image_image] at hq
  obtain ⟨x,hx,he⟩ := hq
  refine ⟨x,hx,?_,he⟩
  exact hc.isClosed.closure_eq ▸ frontier_subset_closure hx
end IndexTheory.Index.RetainedFrontierRepresentatives
#lint- only unusedArguments simpNF synTaut
